# Uniform separation and the three product limits

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

This supplement verifies separation for all even multiplicities. The product asymptotics and the three cluster points are proved under the stated coupling and rate hypotheses. The identification of those hypotheses with the original probability model requires further work.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Tails

[Dicyclic.Tails.q_pos](Solution.lean#L423), [Dicyclic.Tails.P_pos](Solution.lean#L471)

### Growth

[Dicyclic.Growth.atom_nn](Solution.lean#L2929), [Dicyclic.Growth.int_unit](Solution.lean#L2931), [Dicyclic.Growth.inner_nn](Solution.lean#L2943), [Dicyclic.Growth.inner_den](Solution.lean#L2946), [Dicyclic.Growth.inner_num](Solution.lean#L2949), [Dicyclic.Growth.inner_upper](Solution.lean#L2958), [Dicyclic.Growth.part_nn](Solution.lean#L2962), [Dicyclic.Growth.part_upper](Solution.lean#L2966), [Dicyclic.Growth.part_mono](Solution.lean#L2971), [Dicyclic.Growth.part_ge](Solution.lean#L2984), [Dicyclic.Growth.part_pos](Solution.lean#L2990), [Dicyclic.Growth.center_unit](Solution.lean#L2992), [Dicyclic.Growth.center_mul](Solution.lean#L3000), [Dicyclic.Growth.sum_swap](Solution.lean#L3017), [Dicyclic.Growth.x_upper](Solution.lean#L3028), [Dicyclic.Growth.base_nn](Solution.lean#L3031), [Dicyclic.Growth.base_dom](Solution.lean#L3035), [Dicyclic.Growth.reference_product](Solution.lean#L3063), [Dicyclic.Growth.base_tilted](Solution.lean#L3082), [Dicyclic.Growth.err_nn](Solution.lean#L3108), [Dicyclic.Growth.joint_est](Solution.lean#L3111), [Dicyclic.Growth.actual_joint](Solution.lean#L3141), [Dicyclic.Growth.actual_close](Solution.lean#L3158), [Dicyclic.Growth.ref_unit](Solution.lean#L3190), [Dicyclic.Growth.discrepancy](Solution.lean#L3203), [Dicyclic.Growth.point_est](Solution.lean#L3242), [Dicyclic.Growth.boxes](Solution.lean#L3258), [Dicyclic.Growth.approx_unit](Solution.lean#L3270), [Dicyclic.Growth.failure_box](Solution.lean#L3288), [Dicyclic.Growth.failure_transfer](Solution.lean#L3309), [Dicyclic.Growth.joint_rate](Solution.lean#L3325), [Dicyclic.Growth.embed_part](Solution.lean#L3354), [Dicyclic.Growth.embed_dom](Solution.lean#L3362), [Dicyclic.Growth.part_tail](Solution.lean#L3389), [Dicyclic.Growth.center_close](Solution.lean#L3394), [Dicyclic.Growth.translate](Solution.lean#L3409), [Dicyclic.Growth.shift_right](Solution.lean#L3422), [Dicyclic.Growth.shift_left](Solution.lean#L3431), [Dicyclic.Growth.row_nn](Solution.lean#L3443), [Dicyclic.Growth.row_mono](Solution.lean#L3446), [Dicyclic.Growth.row_translate](Solution.lean#L3452), [Dicyclic.Growth.shift_part](Solution.lean#L3461), [Dicyclic.Growth.shift_center](Solution.lean#L3482), [Dicyclic.Growth.tail_geom](Solution.lean#L3496), [Dicyclic.Growth.part_max](Solution.lean#L3502), [Dicyclic.Growth.deficit](Solution.lean#L3512), [Dicyclic.Growth.interior](Solution.lean#L3533), [Dicyclic.Growth.lower_le](Solution.lean#L3544), [Dicyclic.Growth.cut_unit](Solution.lean#L3551), [Dicyclic.Growth.approx_above](Solution.lean#L3558), [Dicyclic.Growth.approx_below](Solution.lean#L3578), [Dicyclic.Growth.squares](Solution.lean#L3593), [Dicyclic.Growth.branch_le](Solution.lean#L3614), [Dicyclic.Growth.geometric_mean](Solution.lean#L3616), [Dicyclic.Growth.separation](Solution.lean#L3621), [Dicyclic.Growth.ordered](Solution.lean#L3638), [Dicyclic.Growth.product_close](Solution.lean#L3648), [Dicyclic.Growth.code_close](Solution.lean#L3657), [Dicyclic.Growth.shift_equiv](Solution.lean#L3666), [Dicyclic.Growth.two_parameter](Solution.lean#L3680), [Dicyclic.Growth.rate](Solution.lean#L3708), [Dicyclic.Growth.external_rate](Solution.lean#L3718), [Dicyclic.Growth.outside_error](Solution.lean#L3728), [Dicyclic.Growth.all_rate](Solution.lean#L3738), [Dicyclic.Growth.center_regular](Solution.lean#L3757), [Dicyclic.Growth.code_regular](Solution.lean#L3765), [Dicyclic.Growth.near](Solution.lean#L3774), [Dicyclic.Growth.pick](Solution.lean#L3796), [Dicyclic.Growth.often_same](Solution.lean#L3820), [Dicyclic.Growth.occurs](Solution.lean#L3832), [Dicyclic.Growth.same_cluster](Solution.lean#L3841), [Dicyclic.Growth.cluster_iff](Solution.lean#L3856), [Dicyclic.Growth.code_different](Solution.lean#L3866), [Dicyclic.Growth.cluster_all](Solution.lean#L3878), [Dicyclic.Growth.exactly_three](Solution.lean#L3887), [Dicyclic.Growth.parity_formula](Solution.lean#L3896), [Dicyclic.Growth.rate_formula](Solution.lean#L3904)

### Consequences

[Dicyclic.even_separated](Solution.lean#L4111), [Dicyclic.three_limits](Solution.lean#L4118)
