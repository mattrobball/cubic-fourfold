module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.local_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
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
theorem regularSpecialization_pairRefinement {K : Type} [Field K]
    {Y' Y B B' : StackOver (Spec (.of K))} {c : ℕ} {d : ℤ}
    (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension B d)
    (hB' : SmoothAlgebraicStackOfDimension B' (d - c))
    (i : StackOver.Hom Y' Y) (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (b : StackOver.Hom B Y) (j : StackOver.Hom B' B) (hj : IsClosedImmersion j.left)
    {P : Scheme.{0}}
    (a : StackInGroupoids.Hom (schemeStack P) B.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) (x : P)
    (hx : StackPoints.ofScheme a x ∈ Set.range (stackPointsMap j.left))
    (hy : StackPoints.ofScheme (a.vcomp b.left) x ∈ Set.range (stackPointsMap i.left))
    (V : P.Opens) (hv : x ∈ V) (Q : Scheme.{0}) (f : Q ⟶ P) [Etale f]
    (z : Q) (hz : f z = x) :
    ∃ (H : Scheme.{0}) (l : H ⟶ Q), IsAffine H ∧ Etale l ∧ z ∈ Set.range l ∧ Set.range (l ≫ f) ⊆ V ∧
      IsIntegral H ∧
      (∃ (C : Scheme.{0}) (k : C ⟶ H) (m : StackInGroupoids.Hom (schemeStack C) B'.X),
        IsIntegral C ∧ AlgebraicGeometry.IsClosedImmersion k ∧
        IsTwoCartesian m (schemeStackMap k) j.left ((schemeStackMap (l ≫ f)).vcomp a)) ∧
      ∃ (T : Over (Spec (.of K))) (t : StackOver.Hom (schemeOverStack T) Y)
        (U : Scheme.{0}) (k : U ⟶ T.left) (q : StackInGroupoids.Hom (schemeStack U) Y'.X)
        (r : H ⟶ T.left),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          ((schemeStackMap r).vcomp t.left) ((schemeStackMap (l ≫ f)).vcomp (a.vcomp b.left))) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        AlgebraicGeometry.IsClosedImmersion k ∧ IsTwoCartesian q (schemeStackMap k) i.left t.left ∧
        ∃ hT : IsAffine T.left, ∃ v : Fin c → Γ(T.left, ⊤),
          k.ker.ideal ⟨⊤, @isAffineOpen_top T.left hT⟩ = Ideal.span (Set.range v) := by
  obtain ⟨A,hA,haZ,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ f ⁻¹ᵁ V from show f z ∈ V by rw [hz]; exact hv)
  have : IsAffine A.toScheme := hA
  let y : A.toScheme := ⟨z,haZ⟩
  let g := A.ι ≫ f
  have gy : g y = x := hz
  let u := (schemeStackMap g).vcomp a
  have hu : IsRepresentableWith (HoldsViaSome @Smooth) u :=
    compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale
      (schemeStackMap_representableEtale g)) ha
  have h1 : StackPoints.ofScheme u y = StackPoints.ofScheme a x := by
    unfold u
    exact (StackPoints.ofScheme_precomp a g y).trans (congrArg _ gy)
  have h2 : StackPoints.ofScheme (u.vcomp b.left) y = StackPoints.ofScheme (a.vcomp b.left) x := by
    refine (StackPoints.ofScheme_eq_of_modification
      (Pseudofunctor.StrongTrans.associator (schemeStackMap g) a b.left).hom.as y).trans ?_
    exact (StackPoints.ofScheme_precomp (a.vcomp b.left) g y).trans (congrArg _ gy)
  obtain ⟨H,l,hH,hl,⟨w,hw⟩,hI,⟨C,k,m,hC,hk,hs⟩,T,t,U,e,q,r,⟨er⟩,ht,hc,he,hT,v,hv'⟩ :=
    regularSpecialization_localPair hY hB hB' i hi b j hj u hu y (h1.symm ▸ hx) (h2.symm ▸ hy)
  refine ⟨H,l ≫ A.ι,hH,inferInstance,⟨w,congrArg A.ι hw⟩,?_,hI,
    ⟨C,k,m,hC,hk,?_⟩,T,t,U,e,q,r,?_,ht,hc,he,hT,v,hv'⟩
  · rintro _ ⟨w,rfl⟩
    exact hsub (l w).property
  · rw [Category.assoc, schemeStackMap_comp_eq]
    exact isTwoCartesian_of_iso_bottom (Pseudofunctor.StrongTrans.associator
      (schemeStackMap l) (schemeStackMap g) a).symm hs
  · rw [Category.assoc, schemeStackMap_comp_eq]
    exact ⟨er ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap l)
      (Pseudofunctor.StrongTrans.associator (schemeStackMap g) a b.left) ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm⟩
end HodgeAtoms.Stack
