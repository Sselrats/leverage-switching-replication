#!/usr/bin/env python3
"""Build the pinned Ito port and audit every imported port source module.

Run only after source writers have stopped. This script does not update Lake
dependencies or download caches. It snapshots both this package and the local
../lean dependency before and after validation, and atomically replaces the
report at each stage so a failed run cannot leave a stale PASSED report.
"""

from __future__ import annotations

from collections import Counter
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
MAIN = ROOT.parent / "lean"
OUT = ROOT / "validation"
REPORT_PATH = OUT / "report.json"
PREFIXES = {"MathFin", "BrownianMotion", "KolmogorovExtension4", "ItoPort"}
VENDORED_PREFIXES = PREFIXES - {"ItoPort"}
CORE_APIS = {
    'ItoPort.ActualAffineFees.adjacent_exists_cost_interval_optimal_rate',
    'ItoPort.ActualAffineFees.pair_value_eq_measure',
    'ItoPort.ActualAffineFees.value_eq_anchor_iff_threshold_le',
    'ItoPort.ActualCIRControl.deficit_div_cost_pow_tendsto',
    'ItoPort.ActualCIRControl.exists_cost_interval_value_and_attainment',
    'ItoPort.ActualCIRControl.exists_cost_interval_value_eq_sum_pair_values',
    'ItoPort.ActualCIRControl.exists_cost_interval_with_derivative',
    'ItoPort.ActualCIRControl.value_eq_anchor_iff_threshold_le',
    'ItoPort.ActualCIRControl.value_remainder_isBigO',
    'ItoPort.ActualCIRHittingMean.firstHit_finite_mean',
    'ItoPort.ActualCIRHittingMean.firstHit_isStoppingTime',
    'ItoPort.ActualCIRHittingMean.firstHit_lintegral_eq',
    'ItoPort.ActualCIRNullOccupation.ae_path_occupation_null_all_horizons',
    'ItoPort.ActualCIRNullOccupation.map_prod_absolutelyContinuous',
    'ItoPort.ActualControlRates.adjacent_exists_cost_interval_optimal_rate',
    'ItoPort.ActualControlRates.pair_exists_optimal_active_rate',
    'ItoPort.ActualControlRates.pair_exists_optimal_policy',
    'ItoPort.ActualControlRates.pair_value_eq_bestHolding_iff_extendedCost_le',
    'ItoPort.ActualControlRates.pair_value_eq_measure',
    'ItoPort.ActualMenuSize.optimal_size_coefficient',
    'ItoPort.ActualMenuSize.sharp_size_bound',
    'ItoPort.ActualMenuSize.strict_size_bound',
    'ItoPort.ActualPairPremiumRegret.exists_uniform_quadratic_regret_bound_ae',
    'ItoPort.ActualPremiumControl.exists_optimal_active_affine',
    'ItoPort.ActualPremiumControl.pair_value_contDiffAt',
    'ItoPort.ActualSubmenuIndispensable.eventually_all_proper_inactive_and_gap',
    'ItoPort.ActualSubmenuIndispensable.eventually_only_full_preserves_value',
    'ItoPort.AdjacentControl.exists_cost_interval_value_and_attainment',
    'ItoPort.AdjacentControlAsymptotics.exists_cost_interval_with_derivative',
    'ItoPort.AdjacentControlAsymptotics.value_remainder_isBigO',
    'ItoPort.AdjacentPairControl.exists_cost_interval_value_eq_sum_pair_values',
    'ItoPort.BlockedIndependentMarks.block_iIndepFun',
    'ItoPort.BlockedIndependentMarks.block_identDistrib',
    'ItoPort.BoundedRangeExample.gammaThreshold_eq_shortThreshold',
    'ItoPort.BranchedCyclePolicyPath.holding',
    'ItoPort.BranchedCyclePolicyPath.return_count',
    'ItoPort.BranchedCyclePolicyRegeneration.all_cycle_entries',
    'ItoPort.BranchedCyclePolicyRegeneration.fromMark_eq',
    'ItoPort.BranchedCyclePolicyReward.selected_eq_reward',
    'ItoPort.BranchedMirrorMarkRegeneration.actual_cycles',
    'ItoPort.BranchedMirrorMarkRegeneration.entrance_actual_cycles',
    'ItoPort.BranchedMirrorPolicyPath.return_count',
    'ItoPort.BranchedMirrorPolicyRegeneration.all_cycle_counts',
    'ItoPort.BranchedMirrorPolicyRegeneration.all_cycle_entries',
    'ItoPort.BranchedMirrorPolicyRegeneration.index_zero_boundary',
    'ItoPort.BranchedMirrorPolicyReward.selected_eq_reward',
    'ItoPort.BrownianStoppingRestartAE.future_hasLaw',
    'ItoPort.BrownianStoppingRestartAE.indep_future',
    'ItoPort.C11CIRBiasIto.exists_filtered_formula',
    'ItoPort.C11CalibratedGain.actual_attainment',
    'ItoPort.C11CanonicalComparison.canonical_middle_le',
    'ItoPort.C11CompactIto.terminal_formula',
    'ItoPort.C11Verification.actual_value_le',
    'ItoPort.CIRAffineFees.optimal_iff',
    'ItoPort.CIRAffineFees.value_eq',
    'ItoPort.CIRBetweenStops.dynkin',
    'ItoPort.CIRBetweenStops.noise_difference',
    'ItoPort.CIRBetweenStopsOccupation.integrable_and_balance',
    'ItoPort.CIRBetweenStopsOccupation.stopped_balance',
    'ItoPort.CIRBiasIto.exists_filtered_formula',
    'ItoPort.CIRBranchedClock.clock_tendsto',
    'ItoPort.CIRBranchedClock.prefix_length_eq',
    'ItoPort.CIRBranchedClock.unbounded',
    'ItoPort.CIRBranchedCycleMarkBounds.firstMark_abs_le',
    'ItoPort.CIRBranchedCycleMarkBounds.mean_duration_pos',
    'ItoPort.CIRBranchedCycleMarkedMoments.fromMark_stopped_measurable',
    'ItoPort.CIRBranchedCycleMarkedMoments.integrable',
    'ItoPort.CIRBranchedCycleMeans.duration_mean',
    'ItoPort.CIRBranchedCycleMeans.mirror_mean',
    'ItoPort.CIRBranchedCycleMeans.nonmirror_mean',
    'ItoPort.CIRBranchedCycleRewards.integrable_mean',
    'ItoPort.CIRBranchedCycleShift.returnFrom_shift',
    'ItoPort.CIRBranchedCycleShift.return_duration_shift',
    'ItoPort.CIRBranchedCycleTimes.lower_probability',
    'ItoPort.CIRBranchedCycleTimes.returnFrom_stopping',
    'ItoPort.CIRBranchedCycleTimes.return_finite_state',
    'ItoPort.CIRBranchedCycleVariation.reward_abs_le',
    'ItoPort.CIRBranchedEntranceCycle.mirror_mean',
    'ItoPort.CIRBranchedEntranceCycle.nonmirror_mean',
    'ItoPort.CIRBranchedEntranceMarks.all_finite_states',
    'ItoPort.CIRBranchedEntranceMarks.integrable',
    'ItoPort.CIRBranchedEntranceMarks.mean_mark_length_pos',
    'ItoPort.CIRBranchedIndependentMarks.mark_indep_past',
    'ItoPort.CIRBranchedIndependentMarks.marks_hasLaw',
    'ItoPort.CIRBranchedIndependentMarks.marks_iIndepFun',
    'ItoPort.CIRBranchedIndependentMarks.marks_integrable',
    'ItoPort.CIRBranchedMarkShift.fromMark_shift',
    'ItoPort.CIRBranchedMirrorRenewal.canonical_mirror_rate',
    'ItoPort.CIRBranchedMirrorRenewal.canonical_mirror_tendsto',
    'ItoPort.CIRBranchedMirrorRenewal.entryJump_pos',
    'ItoPort.CIRBranchedMirrorRenewal.expected_netReward_tendsto',
    'ItoPort.CIRBranchedMirrorRenewal.mean_length_eq',
    'ItoPort.CIRBranchedPolicyRenewal.canonical_nonmirror_rate',
    'ItoPort.CIRBranchedPolicyRenewal.canonical_nonmirror_tendsto',
    'ItoPort.CIRBranchedPolicyRenewal.expected_netReward_tendsto',
    'ItoPort.CIRBranchedPolicyRenewal.meanCycleLength_pos',
    'ItoPort.CIRBranchedPolicyRenewal.mean_length_eq',
    'ItoPort.CIRBranchedRegeneration.all_finite_states',
    'ItoPort.CIRCanonicalHittingMean.lintegral_eq',
    'ItoPort.CIRCanonicalMarkMoments.means',
    'ItoPort.CIRComparison.comparison',
    'ItoPort.CIRComparison.constructed_integral_abs_sub_eq',
    'ItoPort.CIRConstructedProcess.construct',
    'ItoPort.CIRConstructedProcess.exists_filtered_solution',
    'ItoPort.CIRControlRealization.optimal_iff_canonical',
    'ItoPort.CIRControlRealization.value_eq_canonical',
    'ItoPort.CIRCycleOccupation.atStop_measurable',
    'ItoPort.CIRCycleOccupation.increment_measurable',
    'ItoPort.CIRExitTrialCycles.exits_finite_state',
    'ItoPort.CIRExitTrialCycles.starts_finite_state',
    'ItoPort.CIRExitTrialMarks.marks_iIndepFun',
    'ItoPort.CIRExitTrialMarks.marks_identDistrib',
    'ItoPort.CIRExitTrialMoments.failure_count_integrable_and_integral',
    'ItoPort.CIRExitTrialMoments.success_probability',
    'ItoPort.CIRExitTrialReturnReward.accumulatedReturn_integrable_and_integral',
    'ItoPort.CIRExitTrialReturnReward.failed_duration_integrable_and_integral',
    'ItoPort.CIRExitTrialReturnReward.return_duration_on_event',
    'ItoPort.CIRFeller.constructed_expectation',
    'ItoPort.CIRFilteredStoppedBiasNoise.terminalNoise_memLp_centered',
    'ItoPort.CIRFilteredStoppedDynkin.expected_identity',
    'ItoPort.CIRFirstHitMarks.firstMark_integrable',
    'ItoPort.CIRFirstHitMarks.firstMark_stopped_measurable',
    'ItoPort.CIRFirstHitMarks.mean_reward_downward',
    'ItoPort.CIRFirstHitMarks.mean_reward_upward',
    'ItoPort.CIRFourThresholdCycleCount.cycleCount_integrable_and_integral',
    'ItoPort.CIRFourThresholdCycleMeans.mean_duration',
    'ItoPort.CIRFourThresholdCycleMeans.mean_high_mode',
    'ItoPort.CIRFourThresholdCycleMeans.mean_low_mode',
    'ItoPort.CIRFourThresholdCycleMeans.mean_middle_mode',
    'ItoPort.CIRFourThresholdCycleMeans.modeOccupation_integrable',
    'ItoPort.CIRFourThresholdMarkIntegrability.firstMark_integrable',
    'ItoPort.CIRFourThresholdMarkIntegrability.firstMark_mean_count',
    'ItoPort.CIRFourThresholdMarkIntegrability.firstMark_mean_duration_pos',
    'ItoPort.CIRFourThresholdMarkIntegrability.firstMark_running_reward_integrable',
    'ItoPort.CIRFourThresholdOccupation.actual_integrable_mean',
    'ItoPort.CIRFourThresholdOccupation.high_expected',
    'ItoPort.CIRFourThresholdRegeneration.mark_indep_past',
    'ItoPort.CIRFourThresholdRegeneration.marks_iIndepFun',
    'ItoPort.CIRFourThresholdRegeneration.marks_identDistrib',
    'ItoPort.CIRFourThresholdRegeneration.marks_identDistrib_firstMark',
    'ItoPort.CIRFourThresholdRenewal.high_mean_from_a',
    'ItoPort.CIRFourThresholdRenewal.middle_expected',
    'ItoPort.CIRFourThresholdRenewalReward.expected_netReward_firstCycle',
    'ItoPort.CIRFourThresholdRenewalReward.expected_netReward_tendsto',
    'ItoPort.CIRGammaInvariant.expected_reward_tendsto',
    'ItoPort.CIRGammaInvariant.integral_transition',
    'ItoPort.CIRGammaInvariant.integral_transition_real',
    'ItoPort.CIRGreenOccupation.expected_reward_downward',
    'ItoPort.CIRGreenOccupation.expected_reward_upward',
    'ItoPort.CIRGreenOccupation.occupation_eq_downward',
    'ItoPort.CIRGreenOccupation.occupation_eq_upward',
    'ItoPort.CIRIndependentLegs.leg_identDistrib_firstMark',
    'ItoPort.CIRIndependentLegs.leg_integrable',
    'ItoPort.CIRIndependentLegs.legs_iIndepFun',
    'ItoPort.CIRInitialStateControl.value_eq',
    'ItoPort.CIRInitialStateValue.repaired_gain_eq',
    'ItoPort.CIRInitialStateValue.repaired_value_eq',
    'ItoPort.CIRIntegrableFirstHitMarks.firstMark_integrable',
    'ItoPort.CIRIntegrableFirstHitMarks.firstMark_means',
    'ItoPort.CIRIntegrableRestartEvent.reward_on_event',
    'ItoPort.CIRIntegrableRestartEvent.variation_on_event',
    'ItoPort.CIRLyapunovFormula.stoppedLyapunovBound',
    'ItoPort.CIRMarkov.actual_condExp',
    'ItoPort.CIRMarkov.actual_integral',
    'ItoPort.CIRPathCycleChargedMarks.marked_cycles',
    'ItoPort.CIRPathCycleChargedMarks.mean_duration_pos',
    'ItoPort.CIRPathCycleChargedMarks.mean_reward',
    'ItoPort.CIRPathCycleChargedMarks.named_policy_cycle_payoff',
    'ItoPort.CIRPathCycleFrequency.named_policy_expected_count',
    'ItoPort.CIRPathCycleMarks.cycle_indep_past',
    'ItoPort.CIRPathCycleMarks.cycle_means',
    'ItoPort.CIRPathCycleMarks.marked_cycles',
    'ItoPort.CIRPathCycleMarks.named_policy_cycle_payoff',
    'ItoPort.CIRPathCycleRenewal.expected_netReward_green',
    'ItoPort.CIRPathCycleRenewal.expected_netReward_tendsto',
    'ItoPort.CIRPeriodicCycleMarks.cycle_means',
    'ItoPort.CIRPeriodicCycleMarks.cycles_properties',
    'ItoPort.CIRPeriodicCycleMarks.regeneration_state',
    'ItoPort.CIRPeriodicCyclePast.cycle_indep_past',
    'ItoPort.CIRPeriodicCyclePast.future_legs_indep_past',
    'ItoPort.CIRPositiveUniqueness.indistinguishable',
    'ItoPort.CIRRegenerativeFunctional.observable_hasLaw',
    'ItoPort.CIRRegenerativeFunctional.observable_indepFun',
    'ItoPort.CIRRegenerativeMarks.mark_eq_canonical',
    'ItoPort.CIRRegenerativeMarks.mark_hasLaw',
    'ItoPort.CIRRegenerativeMarks.mark_indepFun',
    'ItoPort.CIRRegenerativeTimes.state_at_times',
    'ItoPort.CIRRegenerativeTimes.times_all_finite',
    'ItoPort.CIRScaleCoordinate.scaleOrderIso',
    'ItoPort.CIRScaleSupersolution.canonical_middle_le',
    'ItoPort.CIRScaleTail.flux_mul_E_tendsto',
    'ItoPort.CIRSingletonOccupation.ae_path_countable_occupation_null_all_horizons',
    'ItoPort.CIRStoppingRestart.path_hasLaw',
    'ItoPort.CIRStoppingRestart.path_identification',
    'ItoPort.CIRStoppingRestart.path_indepFun',
    'ItoPort.CIRStoppingRestartEvent.expected_functional_on_event',
    'ItoPort.CIRStrongMarkov.actual_condExp',
    'ItoPort.CIRSwitchingControl.value',
    'ItoPort.CIRSwitchingIto.actualFiniteIdentity',
    'ItoPort.CIRTwoPointCycles.cycles_iIndepFun',
    'ItoPort.CIRTwoPointCycles.cycles_identDistrib',
    'ItoPort.CIRTwoPointCycles.expected_reward_tendsto',
    'ItoPort.CIRTwoPointCycles.mean_length',
    'ItoPort.CIRTwoPointCycles.mean_reward',
    'ItoPort.CIRTwoSidedExit.firstHit_probability',
    'ItoPort.CIRTwoSidedOccupation.integrable_mean',
    'ItoPort.CalibratedPolicyGain.gain_eq_of_finite_ito',
    'ItoPort.CanonicalContactFunctions.contact_derivative_disjunction',
    'ItoPort.CanonicalContactGeometry.exists_canonical_interval',
    'ItoPort.CanonicalContactRoots.beta_contDiffOn',
    'ItoPort.CanonicalContactRoots.gamma_contDiffOn',
    'ItoPort.CanonicalContactRoots.mem_domain_iff_roots',
    'ItoPort.CanonicalCycleReward.entrance_mirror_mean',
    'ItoPort.CanonicalCycleReward.entrance_nonmirror_mean',
    'ItoPort.CanonicalCycleReward.mirrorNetReward_eq_policy',
    'ItoPort.CanonicalCycleReward.mirror_expected_reward',
    'ItoPort.CanonicalCycleReward.mirror_mean',
    'ItoPort.CanonicalCycleReward.nonmirrorNetReward_eq_policy',
    'ItoPort.CanonicalCycleReward.nonmirror_expected_reward',
    'ItoPort.CanonicalCycleReward.nonmirror_mean',
    'ItoPort.CanonicalDeletionCriterion.actual_value_eq_outer_of_upperObstacle',
    'ItoPort.CanonicalDeletionSetup.middle_mean_lt_outer_value_of_low_cost',
    'ItoPort.CanonicalDeletionTheorem.actual_deletion_iff',
    'ItoPort.CanonicalDeletionTheorem.actual_deletion_iff_upperObstacle',
    'ItoPort.CanonicalDeletionTheorem.actual_value_strict_of_not_upperObstacle',
    'ItoPort.CanonicalDeletionVerification.actual_value_eq_of_middle',
    'ItoPort.CanonicalDownwardClockTail.clock_small_linear_bound',
    'ItoPort.CanonicalDownwardHittingMean.firstHit_finite_mean',
    'ItoPort.CanonicalDownwardHittingMean.firstHit_lintegral_eq',
    'ItoPort.CanonicalEntranceClock.bias_regularity',
    'ItoPort.CanonicalEntranceCriterion.gamma_zero_iff_height_test',
    'ItoPort.CanonicalEntranceCriterion.horizontal_isLeast_of_height_test',
    'ItoPort.CanonicalEntranceExample.exists_zero_entrance',
    'ItoPort.CanonicalEntranceExample.gamma_zero',
    'ItoPort.CanonicalEntranceExtension.continuousOn_extendedMiddle',
    'ItoPort.CanonicalEntranceExtension.middle_tendsto_entrance',
    'ItoPort.CanonicalEntranceImprovement.value_strict_all_initial',
    'ItoPort.CanonicalEntryClock.bias_regularity',
    'ItoPort.CanonicalFiniteContact.actual_exists_deletion_test',
    'ItoPort.CanonicalFiniteImprovement.value_strict_all_initial',
    'ItoPort.CanonicalFixedGainMiddle.entry_excess_eq',
    'ItoPort.CanonicalFixedGainMiddle.maximumExcess_isGreatest',
    'ItoPort.CanonicalFixedGainMiddle.middle_eq',
    'ItoPort.CanonicalFixedGainMiddle.value_strict_of_area23',
    'ItoPort.CanonicalFixedGainShooting.exists_unique_auxiliary',
    'ItoPort.CanonicalFixedGainShooting.identifies_canonical',
    'ItoPort.CanonicalImprovementVerification.gain_eq_of_clock',
    'ItoPort.CanonicalLeastMiddle.exists_specification',
    'ItoPort.CanonicalMajorantExistence.majorant_spec',
    'ItoPort.CanonicalMiddleRegularity.exists_regularity',
    'ItoPort.CanonicalMirrorClock.bias_regularity',
    'ItoPort.CanonicalMirrorImprovement.value_strict_all_initial',
    'ItoPort.CanonicalObstacleLimits.scaled_majorant_data',
    'ItoPort.CanonicalObstacleShape.canonical_shape',
    'ItoPort.CanonicalPairObstacle.canonical_obstacle_selection',
    'ItoPort.CanonicalPairTie.canonical_pair_tie',
    'ItoPort.CanonicalPolicyCalibration.mirror_policy_jump_law',
    'ItoPort.CanonicalPolicyCalibration.policy_jump_law',
    'ItoPort.CanonicalScaleShape.canonical_scale_shape',
    'ItoPort.CanonicalTangentEquation.equation_hasDerivAt',
    'ItoPort.CanonicalTangentEquation.exists_search_characterization',
    'ItoPort.CanonicalUpwardHittingMean.firstHit_finite_mean',
    'ItoPort.CanonicalUpwardHittingMean.firstHit_lintegral_eq',
    'ItoPort.CanonicalViolationLocalization.middle_violation_localizes',
    'ItoPort.CertifiedNNControl.gain_lt_full_of_residual_pos_ae_driver',
    'ItoPort.CertifiedNNTransition.exists_unique_zero',
    'ItoPort.CertifiedNNTransition.four_gain_sub_eq',
    'ItoPort.CertifiedNNTransition.residual_hasDerivAt',
    'ItoPort.CertifiedPairBrackets.value_and_roots_on_cost_interval',
    'ItoPort.CertifiedPairBrackets.value_bounds_of_bandAreas',
    'ItoPort.CertifiedPremiumContact.exists_control_transition',
    'ItoPort.CertifiedPremiumContact.exists_unique_contact',
    'ItoPort.CertifiedPremiumContact.physical_bracket',
    'ItoPort.CompactItoFormula.terminal_formula',
    'ItoPort.CompatibleAdjacentControl.value_eq_and_attainment_ae_driver',
    'ItoPort.CompatibleAdjacentUpper.value_eq_and_attainment_ae_driver',
    'ItoPort.CompatibleStochasticCertificate.value_le_ae_driver',
    'ItoPort.ConcaveMajorantContact.affine_on_connectedComponentIn',
    'ItoPort.ConcaveMajorantContact.smooth_fit',
    'ItoPort.ConcaveTailMajorant.exists_majorant',
    'ItoPort.ContactBranchSmooth.exists_smooth_branches',
    'ItoPort.ContactBranches.exists_branches',
    'ItoPort.ContactCoattainment.coattainment_ae_driver',
    'ItoPort.ContactPolicyLeverage.exists_two_optimizers_with_leverage_ae_driver',
    'ItoPort.ContactRootChart.Chart.exists_aux_implicit',
    'ItoPort.ContactRootChart.Chart.exists_gain_implicit',
    'ItoPort.ContactRootChart.exists_chart_of_rootOrder',
    'ItoPort.ContactTransition.exists_two_sided_certificate',
    'ItoPort.ContactValueConvex.exists_convexOn_value_ae_driver',
    'ItoPort.ContactValueKink.actual_one_sided_derivatives_ae',
    'ItoPort.ControlCountRate.exists_cost_interval_optimal_adjacent_rate',
    'ItoPort.ControlCountRatePair.exists_optimal_active_rate',
    'ItoPort.ControlMenuMonotonicity.outer_value_lt_triple_of_pairGap_pos',
    'ItoPort.ControlMenuMonotonicity.value_le_of_injective',
    'ItoPort.ControlPremiumRate.exists_optimal_active_affine',
    'ItoPort.ControlPremiumRate.pair_value_hasDerivAt',
    'ItoPort.CountedOccupationVariation.bounds',
    'ItoPort.DeletionBoundary.unique_local_boundary_ae_driver',
    'ItoPort.EntranceCycleCertificate.delta_bounds',
    'ItoPort.EntranceCycleCertificate.gain_increment_bounds',
    'ItoPort.EntranceCycleControl.exists_improving_policy',
    'ItoPort.EntranceCycleControl.mean_cycleDuration_bounds',
    'ItoPort.EntranceCycleControl.policy_gain',
    'ItoPort.EntranceCycleControl.selected_high_bias',
    'ItoPort.ExplicitAdjacentControl.shape124',
    'ItoPort.ExplicitAdjacentControl.shapeTwo',
    'ItoPort.ExplicitAdjacentIntervals.shape124_endpoint_margin',
    'ItoPort.FiniteContactTest.finite_contact_test',
    'ItoPort.FiniteDerivativeMonotonicity.concave_of_deriv2_nonpos',
    'ItoPort.FiniteMenuControl.value_eq_anchor_iff_threshold_le',
    'ItoPort.FiniteSwitchingIto.expected_identity',
    'ItoPort.FourLevelLengthCounterexample.full_gt_every_short',
    'ItoPort.FourLevelLengthCounterexample.full_minus_short_bounds',
    'ItoPort.FourLevelLengthCounterexample.threshold_eq_fullScore',
    'ItoPort.FourThresholdControl.value_eq_and_attainment_ae_driver',
    'ItoPort.FourThresholdCycleCount.cycle_count',
    'ItoPort.FourThresholdCycleCount.cycle_count_eq_shifted_middle',
    'ItoPort.FourThresholdCycleMarksPath.canonical_measurable',
    'ItoPort.FourThresholdCycleMarksPath.mark_eq_firstMark_shift',
    'ItoPort.FourThresholdCyclePath.return_is_actual_intervention',
    'ItoPort.FourThresholdCycleRotation.exists_return_intervention',
    'ItoPort.FourThresholdCycleRotation.return_is_next_intervention',
    'ItoPort.FourThresholdCycleRotation.upper_is_actual_intervention',
    'ItoPort.FourThresholdFailureCount.actual_counts_eq_geometric',
    'ItoPort.FourThresholdFailureCount.failure_count_integrable_and_integral',
    'ItoPort.FourThresholdFailureCount.intervention_count_integrable_and_integral',
    'ItoPort.FourThresholdHistoryShift.count_shift',
    'ItoPort.FourThresholdHistoryShift.history_shift',
    'ItoPort.FourThresholdHistoryShift.process_shift',
    'ItoPort.FourThresholdLeverage.ellQ_eq_actual_middleSlope',
    'ItoPort.FourThresholdOccupationPath.first_switch_split',
    'ItoPort.FourThresholdOccupationPath.occupation_measurable',
    'ItoPort.FourThresholdOccupationRenewal.first_switch_renewal',
    'ItoPort.FourThresholdOccupationRenewal.high_restart',
    'ItoPort.FourThresholdOccupationRenewal.middle_failure',
    'ItoPort.FourThresholdRegenerationPath.all_cycle_entries',
    'ItoPort.FourThresholdRegenerationPath.cycleTimes_eq_twoPoint',
    'ItoPort.FourThresholdReward.objective_sub_eq',
    'ItoPort.FourThresholdReward.value_eq',
    'ItoPort.FourThresholdRewardPath.primitive_shift',
    'ItoPort.FourThresholdTrialPath.failureCount_at_success',
    'ItoPort.FourThresholdTrialPath.first_upper_eq_success',
    'ItoPort.FrozenFourThresholdBias.jump_calibration',
    'ItoPort.FrozenFourThresholdControl.expectedExposure_tendsto_ellQ',
    'ItoPort.FrozenFourThresholdControl.frozen_gain_affine',
    'ItoPort.FrozenFourThresholdControl.policy_gain',
    'ItoPort.FrozenFourThresholdRate.expectedCount_tendsto_explicit',
    'ItoPort.FrozenFourThresholdRate.initialized_expectedCount_tendsto_explicit',
    'ItoPort.GeometricR100Control.all_proper_inactive_and_strict_gap',
    'ItoPort.GeometricR100Numerics.full_threshold_bounds',
    'ItoPort.GeometricR100Numerics.max_anchored_threshold_bounds',
    'ItoPort.GeometricTrialReward.expected_failureCount',
    'ItoPort.GeometricTrialReward.first_success_ae',
    'ItoPort.GeometricTrialReward.nnrealReward_integrable_and_integral',
    'ItoPort.HighPremiumMenuControl.bestHolding_lt_value',
    'ItoPort.HighPremiumMenuControl.exists_best_holding_lt_value',
    'ItoPort.IIDDelayedRenewalReward.expected_reward_tendsto',
    'ItoPort.InactiveDeletionControl.inactive_outer_dichotomy_ae_driver',
    'ItoPort.InverseGammaDensity.flux_hasDerivAt',
    'ItoPort.InverseGammaDensity.flux_tendsto_atTop',
    'ItoPort.InverseGammaDensity.flux_tendsto_zero',
    'ItoPort.InverseGammaDensity.garch_flux_eq',
    'ItoPort.InverseGammaDensity.integral_density',
    'ItoPort.InverseGammaDensity.integral_firstMoment',
    'ItoPort.ItoClockScaling.continuousMod_smul',
    'ItoPort.ItoClockScaling.terminal',
    'ItoPort.LeastConcaveMajorant.envelope_isLeast',
    'ItoPort.LogSpreadBound.gammaThreshold_eq_anchorMax_of_smallSpread',
    'ItoPort.LogSpreadBound.gammaThreshold_le_finiteLogBound',
    'ItoPort.LogSpreadBound.menu_path_length_lt',
    'ItoPort.MixedCycleControl.actual_average',
    'ItoPort.MixedCycleControl.exists_improving_of_surplus',
    'ItoPort.MixedCycleControl.exists_initialized',
    'ItoPort.MixedCycleCosts.cutoff_lt_ceiling',
    'ItoPort.MixedCycleCosts.cycleCost_eq',
    'ItoPort.MixedCycleCosts.exists_positive_entry_iff',
    'ItoPort.NestedHysteresis.high_implies_high',
    'ItoPort.NestedHysteresisEncoding.process_value',
    'ItoPort.NestedHysteresisEvents.not_simultaneous',
    'ItoPort.NestedHysteresisJumpCount.intrinsicCount_eq_sum',
    'ItoPort.NestedHysteresisJumpCount.jumpSet_eq_events',
    'ItoPort.NominalLogCost.cost_bounds',
    'ItoPort.NominalPremiumContact.actual_control_transition',
    'ItoPort.NominalPremiumContact.actual_value_kink',
    'ItoPort.NominalPremiumContact.exists_unique_contact',
    'ItoPort.NominalPremiumContact.leverage_gap_bounds',
    'ItoPort.NominalPremiumContact.physicalPremium_bounds',
    'ItoPort.NominalPremiumContact.premium_bounds',
    'ItoPort.NormalizedContactSlopes.gap_bounds',
    'ItoPort.NormalizedContactSlopes.scaled_bounds',
    'ItoPort.NormalizedContactSlopes.slopeGap_eq',
    'ItoPort.NormalizedFourThresholdControl.adjacent_gain_lt_value',
    'ItoPort.NormalizedFourThresholdControl.value_bounds',
    'ItoPort.NormalizedFourThresholdControl.value_eq_and_attainment',
    'ItoPort.OneSidedFubini.integrable_prod_of_integrable_upper_bound',
    'ItoPort.PairControl.exists_optimal_active_with_derivatives',
    'ItoPort.PairControl.exists_optimal_policy',
    'ItoPort.PairControl.value_eq_measure',
    'ItoPort.PairStochasticCertificate.value_le_band',
    'ItoPort.PairValueChart.value_contDiffOn_active',
    'ItoPort.PathCycleDecomposition.BalancedFlow.exists_convex_cycle_decomposition',
    'ItoPort.PathCycleMean.gamma_least_potential',
    'ItoPort.PathCycleMean.gamma_primal_dual',
    'ItoPort.PathDynamicProgrammingCost.decision_threshold_iff',
    'ItoPort.PathDynamicProgrammingCost.decision_work_exact',
    'ItoPort.PathDynamicProgrammingCost.decision_work_le',
    'ItoPort.PathLengthDynamicProgrammingCost.program_threshold',
    'ItoPort.PathLengthDynamicProgrammingCost.program_work_le',
    'ItoPort.PathLengthDynamicProgrammingCost.threshold_work_le',
    'ItoPort.PhysicalCIRControl.finiteGain_toPhysical',
    'ItoPort.PhysicalCIRControl.gain_toPhysical',
    'ItoPort.PhysicalCIRControl.value_eq_normalized',
    'ItoPort.PhysicalCIRSDE.constructed_filtered',
    'ItoPort.PhysicalCIRSDE.diffusionClass_coe',
    'ItoPort.PiecewiseItoFormula.terminal_formula',
    'ItoPort.PolicyEndpointMarks.completedReward_eq_integral',
    'ItoPort.PolicyEndpointMarks.completedReward_measurable',
    'ItoPort.PolicyInitializationGain.value_initialLabel_eq',
    'ItoPort.PolicyJumpRelation.truncated_jump_le',
    'ItoPort.PolicyJumpVerification.gain_le_of_bounded_slopes',
    'ItoPort.PolicyTimeChange.transport_count',
    'ItoPort.PolicyTimeChange.transport_inverse',
    'ItoPort.PolicyTimeChange.transport_process',
    'ItoPort.PremiumContactRootBoxes.ordered_of_normalized_boxes',
    'ItoPort.RationalGammaNormalization.inverse_normalization_124_45_bounds',
    'ItoPort.RationalGammaNormalization.normalization_124_45_bounds',
    'ItoPort.RecurrentDensityGeometry.Density.M_strictMonoOn',
    'ItoPort.RecurrentDensityGeometry.Density.M_tendsto_mean',
    'ItoPort.RecurrentDensityGeometry.Density.P_div_q',
    'ItoPort.RecurrentDensityGeometry.Density.exists_unique_pair_residual_zero',
    'ItoPort.RecurrentDensityGeometry.Density.pair_zeros_ordered',
    'ItoPort.RegenerativeVariationBound.partialRewardBound',
    'ItoPort.RegenerativeVariationRenewal.expected_reward_tendsto',
    'ItoPort.RelaxedFourThresholdCyclePath.lower_cycle_count',
    'ItoPort.RelaxedFourThresholdCyclePath.mirror_lower_cycle_count',
    'ItoPort.RelaxedFourThresholdCyclePath.mirror_upper_cycle_count',
    'ItoPort.RelaxedFourThresholdCyclePath.upper_cycle_count',
    'ItoPort.RelaxedFourThresholdPolicy.mirrorPolicy',
    'ItoPort.RelaxedFourThresholdPolicy.policy',
    'ItoPort.RelaxedPolicyShift.count_shift',
    'ItoPort.RelaxedPolicyShift.primitive_shift',
    'ItoPort.RelaxedPolicyShift.process_shift',
    'ItoPort.RenewalCountLimit.iid_expected_count_div_tendsto',
    'ItoPort.RenewalDelayedCount.expected_count_div_tendsto',
    'ItoPort.SequentialHoldingReward.integral_process_at_event',
    'ItoPort.Shape124CanonicalCycle.cycle_mean',
    'ItoPort.Shape124CanonicalCycle.entry_selects_upper',
    'ItoPort.Shape124CanonicalCycle.expected_duration_bounds',
    'ItoPort.Shape124CanonicalCycle.physical_policy_increment',
    'ItoPort.Shape124CanonicalCycle.policy_gain',
    'ItoPort.Shape124CanonicalTable.high_contacts',
    'ItoPort.Shape124CanonicalTable.high_maximum',
    'ItoPort.Shape124CanonicalTable.high_pairGap',
    'ItoPort.Shape124CanonicalTable.high_specification',
    'ItoPort.Shape124CanonicalTable.low_contacts',
    'ItoPort.Shape124CanonicalTable.low_maximum',
    'ItoPort.Shape124CanonicalTable.low_pairGap',
    'ItoPort.Shape124CanonicalTable.low_specification',
    'ItoPort.Shape124ContactStatistics.actual_cycle_statistics',
    'ItoPort.Shape124ContactStatistics.actual_optimizers_with_leverages',
    'ItoPort.Shape124ContactStatistics.contact_statistics',
    'ItoPort.Shape124LowPremiumControl.outer_region',
    'ItoPort.Shape124LowPremiumControl.physical_deletion_eq_zero',
    'ItoPort.Shape124LowPremiumControl.value_eq_outer',
    'ItoPort.Shape124NominalControl.adjacent_gap',
    'ItoPort.Shape124NominalControl.attained',
    'ItoPort.Shape124NominalControl.physical_deletion_bounds',
    'ItoPort.Shape124NominalControl.value_bounds',
    'ItoPort.Shape124NominalMargins.adjacent_bands_contain',
    'ItoPort.Shape124NominalMargins.exists_calibrated_with_margins',
    'ItoPort.Shape124NominalPairValues.adjacentSum_le',
    'ItoPort.Shape124NominalPairValues.pair12_value_bounds',
    'ItoPort.Shape124NominalPairValues.pair13_value_bounds',
    'ItoPort.Shape124NominalPairValues.pair23_value_bounds',
    'ItoPort.Shape124NominalPairs.pair12_tube',
    'ItoPort.Shape124NominalPairs.pair13_tube',
    'ItoPort.Shape124NominalPairs.pair23_tube',
    'ItoPort.Shape124PreciseContact.actual_cycle_rounding',
    'ItoPort.Shape124PreciseContact.contact_rounding',
    'ItoPort.Shape124PreciseContact.premium_mem',
    'ItoPort.Shape124PreciseContact.printed_point_rounding',
    'ItoPort.ShapeTwoBandTouch.existsUnique_actual_touch',
    'ItoPort.ShapeTwoCurveBounds.pair12_root_brackets',
    'ItoPort.ShapeTwoCurveBounds.pair13_root_brackets',
    'ItoPort.ShapeTwoCurveBounds.pair23_root_brackets',
    'ItoPort.ShapeTwoGlobalOptimality.adjacent_optimal_iff',
    'ItoPort.ShapeTwoGlobalOptimality.classification',
    'ItoPort.ShapeTwoGlobalOptimality.contactCost_precise',
    'ItoPort.ShapeTwoGlobalOptimality.exists_unique_global_transition',
    'ItoPort.ShapeTwoGlobalOptimality.first_band_touch',
    'ItoPort.ShapeTwoIntervalKernel.bandArea_bounds',
    'ItoPort.ShapeTwoIntervalKernel.contact_band_value_lower',
    'ItoPort.ShapeTwoIntervalKernel.coupling_bounds',
    'ItoPort.ShapeTwoNNEndpoint.residual_left_neg',
    'ItoPort.ShapeTwoNNEndpoint.residual_right_pos',
    'ItoPort.ShapeTwoNNGeometry.ordered',
    'ItoPort.ShapeTwoNNGeometry.slope_positive',
    'ItoPort.ShapeTwoNNOverlapCover.adjacent_optimal_ae_driver',
    'ItoPort.ShapeTwoNNPreciseEndpoint.residual_left_neg',
    'ItoPort.ShapeTwoNNPreciseEndpoint.residual_right_pos',
    'ItoPort.ShapeTwoNNPrecisePair23.pair23_left',
    'ItoPort.ShapeTwoNNPrecisePair23.pair23_right',
    'ItoPort.ShapeTwoNNPrecisePairs.pair12_left',
    'ItoPort.ShapeTwoNNPrecisePairs.pair12_right',
    'ItoPort.ShapeTwoNNStripBounds.strip_bounds',
    'ItoPort.ShapeTwoNNTransition.exists_unique_precise_local_transition_ae_driver',
    'ItoPort.ShapeTwoPair23Certificate.pair23_tube',
    'ItoPort.ShapeTwoPairCertificate.pair12_tube',
    'ItoPort.ShapeTwoPairCertificate.pair13_tube',
    'ItoPort.ShapeTwoResidualBounds.coupling_box_bounds',
    'ItoPort.ShapeTwoSuccessorControl.adjacent_value_and_strict_gap',
    'ItoPort.ShapeTwoSuccessorControl.value_and_named_attainment',
    'ItoPort.ShapeTwoZeroAnchor.adjacent_optimal_ae_driver',
    'ItoPort.ShiftedCompatibleUpper.outer_region_ae_driver',
    'ItoPort.SigmaEndpoints.crossing_tendsto_zero',
    'ItoPort.SigmaEndpoints.sigma_bijOn',
    'ItoPort.SigmaEndpoints.sigma_second_tendsto_zero',
    'ItoPort.SigmaImproperIntegral.crossing_log_bound',
    'ItoPort.SigmaImproperIntegral.sigma_improper_tendsto',
    'ItoPort.SigmaImproperIntegral.sigma_intervalIntegrable',
    'ItoPort.SigmaImproperIntegral.sigma_log_bound',
    'ItoPort.SigmaImproperIntegral.theta_exp_lower_paper',
    'ItoPort.SigmaSmooth.crossing_contDiffOn',
    'ItoPort.SigmaSmooth.sigma_contDiffOn',
    'ItoPort.StochasticVerificationLimit.value_le_of_bounded_slopes',
    'ItoPort.StoppedL2Limit.memLp_and_centered',
    'ItoPort.StoppingTimeFiniteMean.finite_mean_of_cap_bound',
    'ItoPort.SublinearSurvivalLimit.integral_tendsto_zero',
    'ItoPort.ThetaAllDerivatives.iteratedDeriv_eq_integral',
    'ItoPort.ThetaAllDerivatives.iteratedDeriv_pos',
    'ItoPort.ThetaAllDerivatives.theta_contDiff',
    'ItoPort.ThetaAllDerivatives.theta_tendsto_atTop',
    'ItoPort.ThetaHypergeometric.gamma_ratio_eq_hypergeometric',
    'ItoPort.ThetaHypergeometric.hypergeometric_radius',
    'ItoPort.ThetaHypergeometric.theta_eq_gamma_mul_regularizedHGFun',
    'ItoPort.ThetaHypergeometric.theta_hasSum',
    'ItoPort.ThreeLevelStochasticExample.all_pairs_inactive_full_active',
    'ItoPort.ThreeLevelStochasticExample.increment_not_submodular',
    'ItoPort.ThreeLevelStochasticExample.policy_gain_enclosure',
    'ItoPort.ThreeLevelStochasticExample.policy_gain_gt_printed',
    'ItoPort.TransverseContactControl.exists_two_sided_control_ae_driver',
    'ItoPort.TransverseContactRegret.exists_outer_policy_physical_regret',
    'ItoPort.TransverseContactRegret.exists_outer_policy_regret',
    'MathFin.ItoIntegralBrownian.itoSimple_stepSP',
    'MathFin.ItoIntegralBrownian.itoSimple_sum',
    'MathFin.ItoIntegralBrownian.stepSP',
    'MathFin.ItoIntegralCLM.itoIntegralCLM_T',
    'MathFin.ItoIntegralCLM.itoIntegralCLM_T_norm',
    'MathFin.ItoIntegralCLM.itoIntegralCLM_T_simpleAssembly_T',
    'MathFin.ItoIntegralProcessGeneral.integral_itoIntegralCLM_T',
    'MathFin.ItoIntegralProcessGeneral.itoIntegralProcessGen_isMartingale',
    'MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification',
    'MathFin.SDEExistence.picardMap_exists_unique_fixedPoint',
    'MathFin.SDEExistence.sde_pathwise_decomposition',
    'MathFin.itoIntegralCLM_T_eq_itoProcessCLM_of_vanishes_after',
    'MathFin.itoIntegralCLM_T_restrictAfterCLM',
    'MathFin.itoIntegralCLM_T_smulAdapted',
    'MathFin.itoProcessCLM_eq_zero_of_vanishes_before',
    'ProbabilityTheory.continuous_brownian',
    'ProbabilityTheory.isBrownianReal_brownian',
    'ProbabilityTheory.measurable_brownian',
}
CONFIG_NAMES = {
    "lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json",
    "validate.py", "source-baseline.json", ".gitignore", "THIRD_PARTY.json",
}
EXCLUDED_DIRS = {".lake", ".git", "__pycache__", "validation"}


class ValidationError(Exception):
    """A failed command, missing artifact, or inconsistent audit result."""


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_report(report: dict) -> None:
    temporary = OUT / f".report.{os.getpid()}.tmp"
    temporary.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    temporary.replace(REPORT_PATH)


def source_files(package: Path) -> set[Path]:
    """Lean sources, root configuration/provenance, and all vendored records.

    Prune build/dependency directories instead of traversing their potentially
    large trees. Licenses and other third_party records are included regardless
    of extension. A new source or license therefore changes the snapshot.
    """
    files: set[Path] = set()
    for directory, dirs, names in os.walk(package):
        dirs[:] = sorted(d for d in dirs if d not in EXCLUDED_DIRS)
        parent = Path(directory)
        for name in names:
            path = parent / name
            relative = path.relative_to(package)
            if (path.suffix == ".lean" or
                    (parent == package and name in CONFIG_NAMES) or
                    "third_party" in relative.parts or
                    name.upper().startswith(("LICENSE", "COPYING", "NOTICE"))):
                files.add(path)
    return files


def snapshot() -> dict[str, str]:
    files = source_files(ROOT) | source_files(MAIN)
    baseline = MAIN / "validation" / "report.json"
    if baseline.is_file():
        files.add(baseline)
    return {path.relative_to(ROOT.parent).as_posix(): sha256(path)
            for path in sorted(files)}


def manuscript_snapshot() -> dict[str, str]:
    """Hash the current manuscript target separately from the preserved main pin."""
    baseline = json.loads((ROOT / "source-baseline.json").read_text())
    expected = baseline.get("sha256")
    if not isinstance(expected, dict) or not expected:
        raise ValidationError("Port manuscript baseline has no source hashes")
    repository = ROOT.parent.parent
    actual: dict[str, str] = {}
    for name, expected_hash in sorted(expected.items()):
        path = Path(name)
        if (path.is_absolute() or ".." in path.parts or
                path.parts[0] != "draft" or path.suffix != ".tex" or
                not isinstance(expected_hash, str)):
            raise ValidationError(f"Invalid manuscript baseline entry: {name}")
        actual[name] = sha256(repository / path)
    return actual


def inspect_manuscript(actual: dict[str, str]) -> dict:
    baseline = json.loads((ROOT / "source-baseline.json").read_text())
    changed = sorted(name for name, digest in baseline["sha256"].items()
                     if actual.get(name) != digest)
    return {"status": "REVIEW_REQUIRED" if changed else "MATCH",
            "version": baseline["version"], "snapshot_kind": baseline["snapshot_kind"],
            "primary_manuscript": baseline["primary_manuscript"],
            "correspondence_review": baseline["correspondence_review"],
            "sha256": actual, "changed_manuscripts": changed,
            "scope": "Hash agreement only; theorem correspondence is reviewed separately."}


def require_inputs() -> None:
    for package in (ROOT, MAIN):
        for name in ("lean-toolchain", "lake-manifest.json", "Audit.lean", "validate.py"):
            if not (package / name).is_file():
                raise ValidationError(f"Required input is missing: {package / name}")
        if not any((package / name).is_file() for name in ("lakefile.lean", "lakefile.toml")):
            raise ValidationError(f"No Lake configuration found in {package}")
    for name in ("ItoPort.lean", "THIRD_PARTY.json", "source-baseline.json"):
        if not (ROOT / name).is_file():
            raise ValidationError(f"Required port input is missing: {name}")
    provenance = json.loads((ROOT / "THIRD_PARTY.json").read_text())
    for name, project in provenance["projects"].items():
        license_path = ROOT / project["license_file"]
        if not license_path.is_file() or license_path.stat().st_size == 0:
            raise ValidationError(f"Missing or empty license for {name}: {license_path}")


def expected_modules(sources: dict[str, str]) -> set[str]:
    modules = set()
    for filename in sources:
        path = Path(filename)
        if path.parts[0] != ROOT.name or path.suffix != ".lean":
            continue
        relative = Path(*path.parts[1:])
        # lakefile.lean is a snapshotted configuration, not a library module.
        if relative.as_posix() in {"Audit.lean", "lakefile.lean"}:
            continue
        module = ".".join(relative.with_suffix("").parts)
        if module.split(".")[0] not in PREFIXES:
            raise ValidationError(f"Port source is outside the audited prefixes: {relative}")
        modules.add(module)
    if not modules or "ItoPort" not in modules:
        raise ValidationError("The expected port module set is empty or lacks ItoPort")
    return modules


def inspect_main_baseline(sources: dict[str, str]) -> dict:
    """Preserve the existing main audit without rerunning it or hashing docs."""
    path = MAIN / "validation" / "report.json"
    baseline = json.loads(path.read_text())
    if baseline.get("status") != "PASSED":
        raise ValidationError("The local Switching baseline report is not PASSED")
    hashes = baseline.get("sha256")
    if not isinstance(hashes, dict) or not hashes:
        raise ValidationError("The local Switching baseline has no source hashes")
    current = {name.removeprefix("lean/"): sha for name, sha in sources.items()
               if name.startswith("lean/") and name != "lean/validation/report.json"}
    lean_sources = {name for name in current if name.endswith(".lean")}
    uncovered = sorted(lean_sources - hashes.keys())
    if uncovered:
        raise ValidationError(f"Main Lean sources missing from its audit baseline: {uncovered}")
    # Match baseline source/config records, not README or other documentation.
    relevant = {name for name in hashes if name in current or
                (name.endswith(".lean") and ".lake" not in Path(name).parts) or
                name in CONFIG_NAMES}
    changed = sorted(name for name in relevant if current.get(name) != hashes[name])
    if changed:
        raise ValidationError(f"Main source/config differs from its audited baseline: {changed}")
    summary = baseline.get("audit_summary", "")
    if not re.fullmatch(r"AUDIT_OK declarations=\d+ theorems=\d+", summary):
        raise ValidationError("Main baseline lacks its expected completed audit summary")
    return {"status": "PRESERVED", "report": "../lean/validation/report.json",
            "report_sha256": sources["lean/validation/report.json"],
            "audit_summary": summary, "timestamp_utc": baseline.get("timestamp_utc"),
            "matched_source_config_files": len(relevant), "covered_lean_sources": len(lean_sources),
            "rerun": False}


def inspect_provenance(sources: dict[str, str]) -> dict:
    provenance = json.loads((ROOT / "THIRD_PARTY.json").read_text())
    records = provenance.get("files")
    projects = provenance.get("projects")
    if not isinstance(records, dict) or not isinstance(projects, dict):
        raise ValidationError("THIRD_PARTY.json must contain files and projects objects")
    if set(projects) != VENDORED_PREFIXES:
        raise ValidationError("THIRD_PARTY project inventory differs from the three vendored prefixes")
    actual = {name.removeprefix("ito_port/") for name in sources
              if name.startswith("ito_port/") and name.endswith(".lean") and
              Path(name).parts[1] in VENDORED_PREFIXES}
    if set(records) != actual:
        raise ValidationError(f"Vendored source inventory mismatch: missing={sorted(actual - records.keys())}, "
                              f"unexpected={sorted(records.keys() - actual)}")
    modified = []
    for name, record in sorted(records.items()):
        if not isinstance(record, dict):
            raise ValidationError(f"Invalid provenance record for {name}")
        if record.get("project") != Path(name).parts[0]:
            raise ValidationError(f"Incorrect provenance project for {name}")
        upstream_hash = record.get("upstream_sha256", "")
        ported_hash = record.get("ported_sha256", "")
        if not all(re.fullmatch(r"[0-9a-f]{64}", value) for value in (upstream_hash, ported_hash)):
            raise ValidationError(f"Missing or invalid upstream_sha256/ported_sha256 for {name}")
        if ported_hash != sources[f"ito_port/{name}"]:
            raise ValidationError(f"Current source hash differs from ported_sha256: {name}")
        changes = record.get("changes")
        notice = record.get("modification_notice", "")
        if not isinstance(changes, list) or not isinstance(notice, str):
            raise ValidationError(f"Invalid change record or modification_notice for {name}")
        if ported_hash != upstream_hash:
            if not changes or any(not isinstance(change, str) or not change.strip() for change in changes):
                raise ValidationError(f"Modified upstream source lacks nonempty change records: {name}")
            if not notice.strip() or notice not in (ROOT / name).read_text():
                raise ValidationError(f"Modified upstream source lacks its recorded modification notice: {name}")
            modified.append(name)
        elif changes or notice.strip():
            raise ValidationError(f"Identical upstream source must have no change records or notice: {name}")
    adaptations = provenance.get("derived_files", {})
    if not isinstance(adaptations, dict):
        raise ValidationError("THIRD_PARTY derived_files must be an object")
    for name, record in sorted(adaptations.items()):
        if (not name.startswith("ItoPort/") or not name.endswith(".lean") or
                f"ito_port/{name}" not in sources or not isinstance(record, dict)):
            raise ValidationError(f"Invalid local proof adaptation record: {name}")
        if record.get("project") not in projects:
            raise ValidationError(f"Unknown upstream project for adaptation: {name}")
        upstream = record.get("upstream_path", "")
        if (not isinstance(upstream, str) or not upstream.endswith(".lean") or
                Path(upstream).is_absolute() or ".." in Path(upstream).parts):
            raise ValidationError(f"Invalid upstream path for adaptation: {name}")
        hashes = [record.get(field, "") for field in ("upstream_sha256", "ported_sha256")]
        if not all(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value)
                   for value in hashes):
            raise ValidationError(f"Missing source hashes for adaptation: {name}")
        if hashes[1] != sources[f"ito_port/{name}"]:
            raise ValidationError(f"Current adaptation hash differs from provenance: {name}")
        changes = record.get("changes")
        notice = record.get("modification_notice", "")
        if (not isinstance(changes, list) or not changes or
                any(not isinstance(change, str) or not change.strip() for change in changes) or
                not isinstance(notice, str) or not notice.strip() or
                notice not in (ROOT / name).read_text()):
            raise ValidationError(f"Missing change record or source notice for adaptation: {name}")
    return {"status": "MATCH", "source_files": len(records), "modified_files": modified,
            "unchanged_files": len(records) - len(modified),
            "derived_source_files": sorted(adaptations)}


def log_tail(path: Path, limit: int = 16_384) -> str:
    if not path.exists():
        return ""
    with path.open("rb") as stream:
        stream.seek(max(0, path.stat().st_size - limit))
        return stream.read().decode("utf-8", errors="replace")


def run_step(label: str, command: list[str], env: dict[str, str], report: dict) -> Path:
    report["stage"] = label
    record = {"stage": label, "command": command, "started_utc": utc_now(),
              "log": f"validation/{label}.log"}
    report["steps"].append(record)
    write_report(report)
    print(f"Running {label}...", flush=True)
    log = OUT / f"{label}.log"
    started = time.monotonic()
    with log.open("w") as stream:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream,
                                stderr=subprocess.STDOUT, check=False)
    record.update(returncode=result.returncode,
                  elapsed_seconds=round(time.monotonic() - started, 3),
                  log_sha256=sha256(log))
    write_report(report)
    if result.returncode != 0:
        print(log_tail(log), file=sys.stderr)
        raise ValidationError(f"{label} failed with exit code {result.returncode}; see {log}")
    return log


def mathlib_entry(package: Path) -> tuple[dict, Path]:
    manifest = json.loads((package / "lake-manifest.json").read_text())
    entries = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    if len(entries) != 1 or entries[0].get("type") != "git":
        raise ValidationError(f"Expected one Git-pinned mathlib dependency in {package}")
    entry = entries[0]
    if not re.fullmatch(r"[0-9a-f]{40}", entry.get("rev", "")):
        raise ValidationError(f"mathlib is not pinned to a full commit in {package}")
    directory = package / manifest.get("packagesDir", ".lake/packages") / "mathlib"
    return entry, directory


def record_environment(lake: str, env: dict[str, str], report: dict) -> None:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    local = [p for p in manifest["packages"] if p["name"] == "switching"]
    if (len(local) != 1 or local[0].get("type") != "path" or
            (ROOT / local[0].get("dir", "")).resolve() != MAIN.resolve()):
        raise ValidationError("Local switching dependency is not the snapshotted ../lean package")
    report["switching_dependency"] = {"type": "path", "directory": str(MAIN.resolve())}
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    main_toolchain = (MAIN / "lean-toolchain").read_text().strip()
    if toolchain != main_toolchain:
        raise ValidationError("Port and local Switching toolchain pins differ")
    report["toolchain"] = toolchain
    version_log = run_step("lean-version", [lake, "env", "lean", "--version"], env, report)
    actual_version = version_log.read_text().strip()
    report["lean_version"] = actual_version
    pin = re.search(r":v([0-9]+\.[0-9]+\.[0-9]+(?:-[^\s]+)?)$", toolchain)
    actual = re.search(r"\bversion\s+([^,\s]+)", actual_version)
    if not pin or not actual or pin.group(1) != actual.group(1):
        raise ValidationError(f"Lean version does not match toolchain pin: {actual_version}")
    entry, directory = mathlib_entry(ROOT)
    main_entry, _ = mathlib_entry(MAIN)
    if entry["rev"] != main_entry["rev"]:
        raise ValidationError("Port and local Switching mathlib commit pins differ")
    commit_log = run_step("mathlib-commit",
                          ["git", "-C", str(directory), "rev-parse", "HEAD"], env, report)
    actual_commit = commit_log.read_text().strip()
    report["mathlib"] = {"url": entry["url"], "pinned_commit": entry["rev"],
                         "actual_commit": actual_commit, "directory": str(directory.resolve())}
    if actual_commit != entry["rev"]:
        raise ValidationError("Installed mathlib HEAD differs from its manifest pin")
    run_step("mathlib-clean", ["git", "-C", str(directory), "diff", "--quiet", "HEAD", "--"],
             env, report)
    report["mathlib"]["tracked_worktree_clean"] = True
    report["upstream_projects"] = json.loads((ROOT / "THIRD_PARTY.json").read_text())["projects"]


def inspect_audit(path: Path, expected: set[str]) -> dict:
    """Require complete, unique machine markers and exact source coverage."""
    modules: list[str] = []
    declarations: list[str] = []
    core_apis: list[str] = []
    core_summaries: list[int] = []
    port_summaries: list[tuple[int, int, int]] = []
    with path.open() as stream:
        for raw_line in stream:
            line = raw_line.rstrip("\r\n")
            if line.startswith("AUDIT_MODULE "):
                modules.append(line.removeprefix("AUDIT_MODULE "))
            if match := re.match(r"^AXIOMS (.+?):", line):
                declarations.append(match.group(1))
            if match := re.match(r"^CORE_API ([^\s:]+):", line):
                core_apis.append(match.group(1))
            if match := re.fullmatch(r"CORE_API_OK targets=(\d+)", line):
                core_summaries.append(int(match.group(1)))
            if match := re.fullmatch(
                    r"PORT_AUDIT_OK declarations=(\d+) theorems=(\d+) modules=(\d+)", line):
                port_summaries.append(tuple(map(int, match.groups())))
    if core_summaries != [len(CORE_APIS)] or len(port_summaries) != 1:
        raise ValidationError("Missing, duplicate, or incorrect CORE_API_OK / PORT_AUDIT_OK markers")
    for label, names in (("module", modules), ("declaration", declarations), ("core API", core_apis)):
        duplicates = sorted(name for name, count in Counter(names).items() if count != 1)
        if duplicates:
            raise ValidationError(f"Duplicate {label} audit records: {duplicates[:10]}")
    audited = set(modules)
    if audited != expected:
        raise ValidationError(f"Port module coverage mismatch: missing={sorted(expected - audited)}, "
                              f"unexpected={sorted(audited - expected)}")
    if set(core_apis) != CORE_APIS:
        raise ValidationError(f"Core API coverage mismatch: missing={sorted(CORE_APIS - set(core_apis))}, "
                              f"unexpected={sorted(set(core_apis) - CORE_APIS)}")
    declaration_count, theorem_count, module_count = port_summaries[0]
    if (declaration_count != len(declarations) or module_count != len(modules) or
            not 0 < theorem_count <= declaration_count):
        raise ValidationError("Audit counts are empty or disagree with emitted declaration/module records")
    return {"declarations": declaration_count, "theorems": theorem_count,
            "modules": module_count, "audited_modules": sorted(audited),
            "core_apis": sorted(core_apis), "core_targets": len(core_apis),
            "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "summary": (f"PORT_AUDIT_OK declarations={declaration_count} "
                        f"theorems={theorem_count} modules={module_count}")}


def main() -> int:
    argparse.ArgumentParser(description=__doc__).parse_args()
    OUT.mkdir(exist_ok=True)
    report = {"status": "RUNNING", "stage": "inputs", "started_utc": utc_now(), "steps": [],
              "scope": "All port-origin declarations and required APIs, including actual CIR construction, finite-knot stochastic verification, and the current v6.4.3 stochastic-control consumers and analytic extensions. Mathematical scope and remaining manuscript results are documented in README.md and MANUSCRIPT_V643.md.",
              "snapshot_packages": [str(ROOT), str(MAIN)]}
    write_report(report)
    before: dict[str, str] | None = None
    manuscript_before: dict[str, str] | None = None
    exit_code = 1
    try:
        require_inputs()
        before = snapshot()
        report["sha256_before"] = before
        manuscript_before = manuscript_snapshot()
        report["manuscript_alignment"] = inspect_manuscript(manuscript_before)
        if report["manuscript_alignment"]["status"] != "MATCH":
            raise ValidationError("Manuscript differs from the reviewed port baseline")
        expected = expected_modules(before)
        report["expected_modules"] = sorted(expected)
        report["stage"] = "main_audit_baseline"
        write_report(report)
        report["main_audit_baseline"] = inspect_main_baseline(before)
        report["stage"] = "provenance"
        write_report(report)
        report["provenance"] = inspect_provenance(before)
        lake = shutil.which("lake")
        if lake is None:
            candidate = Path.home() / ".elan" / "bin" / "lake"
            if candidate.is_file():
                lake = str(candidate)
        if lake is None:
            raise ValidationError("Lake is missing; install/configure elan before validating")
        env = os.environ.copy()
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
        env["LAKE_NO_CACHE"] = "1"
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        record_environment(lake, env, report)
        run_step("build", [lake, "--wfail", "build"], env, report)
        audit_log = run_step("axioms", [lake, "env", "lean", "-DwarningAsError=true", "Audit.lean"],
                             env, report)
        report["stage"] = "audit_coverage"
        write_report(report)
        report["audit"] = inspect_audit(audit_log, expected)
        exit_code = 0
    except KeyboardInterrupt:
        report.update(status="FAILED", error="Validation interrupted", failed_step=report["stage"])
        exit_code = 130
    except (ValidationError, OSError, ValueError, KeyError, TypeError) as error:
        report.update(status="FAILED", error=str(error), failed_step=report["stage"])
        print(f"Validation failed: {error}", file=sys.stderr)
    finally:
        if manuscript_before is not None:
            try:
                manuscript_after = manuscript_snapshot()
                report["manuscript_sha256_after"] = manuscript_after
                changed_manuscripts = sorted(
                    name for name in manuscript_before.keys() | manuscript_after.keys()
                    if manuscript_before.get(name) != manuscript_after.get(name))
                report["manuscript_source_stability"] = (
                    "CHANGED" if changed_manuscripts else "UNCHANGED")
                if changed_manuscripts:
                    report.update(status="FAILED", failed_step="manuscript_source_stability",
                                  error="Manuscript sources changed during validation")
                    report["changed_manuscripts_during_validation"] = changed_manuscripts
                    exit_code = 1
            except (OSError, ValueError, KeyError, TypeError, ValidationError) as error:
                report.update(status="FAILED", failed_step="manuscript_final_snapshot",
                              error=str(error))
                exit_code = 1
        if before is not None:
            try:
                after = snapshot()
                report["sha256_after"] = after
                changed = sorted(name for name in before.keys() | after.keys()
                                 if before.get(name) != after.get(name))
                report["changed_sources"] = changed
                report["source_stability"] = "CHANGED" if changed else "UNCHANGED"
                if changed:
                    report.update(status="FAILED", failed_step="source_stability",
                                  error="Source/configuration/provenance changed during validation; rerun after freeze")
                    print(f"Sources changed during validation: {changed}", file=sys.stderr)
                    exit_code = 1
            except OSError as error:
                report.update(status="FAILED", failed_step="final_snapshot", error=str(error))
                exit_code = 1
        if exit_code == 0:
            report.update(status="PASSED", stage="complete")
        elif report["status"] == "RUNNING":
            report.update(status="FAILED", failed_step=report["stage"])
        report["finished_utc"] = utc_now()
        write_report(report)
    if exit_code == 0:
        print(report["audit"]["summary"])
    print(f"Validation report: {REPORT_PATH}")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
