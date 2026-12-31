module
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.target_refinement
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_pair
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.integral_centre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.over_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Shrink a compatible neighbourhood to keep exactly the two components
through the chosen point, one in the ambient and one in the centre. -/
theorem regularSpecialization_localPair {K : Type} [Field K]
    {Y' Y B B' : StackOver (Spec (.of K))} {c : ℕ} {d : ℤ}
    (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' (d - c))
    (i : StackOver.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (b : StackOver.Hom B Y) (j : StackOver.Hom B' B) (hj : IsClosedImmersion j.left)
    {P : Scheme.{0}} [IsAffine P]
    (a : StackInGroupoids.Hom (schemeStack P) B.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) (x : P)
    (hx : StackPoints.ofScheme a x ∈ Set.range (stackPointsMap j.left))
    (hy : StackPoints.ofScheme (a.vcomp b.left) x ∈ Set.range (stackPointsMap i.left)) :
    ∃ (H : Scheme.{0}) (l : H ⟶ P), IsAffine H ∧ Etale l ∧ x ∈ Set.range l ∧
      IsIntegral H ∧
      (∃ (C : Scheme.{0}) (k : C ⟶ H) (m : StackInGroupoids.Hom (schemeStack C) B'.X),
        IsIntegral C ∧ AlgebraicGeometry.IsClosedImmersion k ∧
        IsTwoCartesian m (schemeStackMap k) j.left ((schemeStackMap l).vcomp a)) ∧
      ∃ (T : Over (Spec (.of K))) (t : StackOver.Hom (schemeOverStack T) Y)
        (U : Scheme.{0}) (k : U ⟶ T.left) (q : StackInGroupoids.Hom (schemeStack U) Y'.X)
        (r : H ⟶ T.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t.left) ((schemeStackMap l).vcomp (a.vcomp b.left))) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t.left ∧
        ∃ hT : IsAffine T.left, ∃ v : Fin c → Γ(T.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v) := by
  obtain ⟨p, hp, g, hg⟩ := regularSpecialization_overChart hB b a ha
  have : IsAffine (Over.mk p).left := inferInstanceAs (IsAffine P)
  have : LocallyOfFiniteType (Over.mk p).hom := inferInstanceAs (LocallyOfFiniteType p)
  obtain ⟨T,t,U,k,q,H,l,r,hl,⟨y,ey⟩,⟨er⟩,ht,hk,cart,hT,v,hv⟩ :=
    regularSpecialization_targetRefinement hY i hi (Over.mk p) g x (by rw [hg]; exact hy)
  rw [hg] at er
  let u := (schemeStackMap l).vcomp a
  have hu : IsRepresentableWith (HoldsViaSome @Smooth) u :=
    compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale
      (schemeStackMap_representableEtale l)) ha
  obtain ⟨C,m,f,hm,hf⟩ := exists_scheme_closed_chart j.left hj u
  have hy' : StackPoints.ofScheme u y = StackPoints.ofScheme a x := by
    unfold u
    rw [schemeStackMap_def, StackPoints.ofScheme_precomp, ey]
  obtain ⟨z,hz⟩ := (regularSpecialization_centreRange m hf y).mp (hy'.symm ▸ hx)
  obtain ⟨p',hp',hm'⟩ := regularSpecialization_smoothPair hB hB' j m f u hu hf
  obtain ⟨V,hV,-,hAff,hInt,hC⟩ := regularSpecialization_integralCentre m p' z ⊤ trivial
  refine ⟨_, V.ι ≫ l, hAff, inferInstance, ⟨⟨m z,hV⟩, (congrArg l hz).trans ey⟩, hInt,
    ⟨_, m ∣_ V, (schemeStackMap (m ⁻¹ᵁ V).ι).vcomp f, hC, inferInstance, ?_⟩,
    T,t,U,k,q,V.ι ≫ r,?_,ht,hk,cart,hT,v,hv⟩
  · rw [schemeStackMap_comp_eq]
    have pb := isTwoCartesian_paste_left hf
      (schemePullbackIsTwoCartesian (isPullback_morphismRestrict m V).flip) rfl rfl
    exact isTwoCartesian_of_iso_bottom (Pseudofunctor.StrongTrans.associator (schemeStackMap V.ι) (schemeStackMap l) a).symm pb
  · rw [schemeStackMap_comp_eq, schemeStackMap_comp_eq]
    exact ⟨Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap V.ι) er ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm⟩
end HodgeAtoms.Stack
