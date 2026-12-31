module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_etaleAt_generic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.coarse_open_immersion_points_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ExtendedEtale.PointwiseEtale
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.CancellationAt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The second projection `S = U ×_A Spec F ⟶ Spec F` is étale at every point
of `S`: at such a point the source stalk is a field finite separable over `F`
(the generic gerbe is étale over the residue field at the generic point of
`A`, and étale-ness at the point is stable under the base change to `Spec F`). -/
@[blueprint "generic_chart_fibre_snd_etale_at"]
theorem genericChartFibre_sndEtaleAt {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : AlgebraicGeometry.IsReduced U) (hA : AlgebraicGeometry.IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j)))) :
    ∀ x : (Limits.pullback s φ : Scheme.{u}),
      Stacks.AlgebraicGeometry.EtaleAt (Limits.pullback.snd s φ) x := by
  classical
  intro x
  -- The selected coarse open `V` and its open immersion `e` into the coarse space.
  let c := selectedCoarseDenseAffineOpen X Y
  let V := c.2.2.1
  haveI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X Y).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  have he : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
  -- The point `u` of `U` under `x` lies over the generic point of `A`.
  let u : U := Limits.pullback.fst s φ x
  have hsu : s u = genericPoint A := by
    have h := congrArg (fun m : (Limits.pullback s φ : Scheme.{u}) ⟶ A => m x)
      (Limits.pullback.condition (f := s) (g := φ))
    simp only [Scheme.Hom.comp_apply] at h
    have hpt : Limits.pullback.snd s φ x = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    exact h.trans (by rw [hpt]; exact hφ)
  -- The coarse presheaf map of the chart is `s` followed by `j`.
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (a.vcomp c.2.1.left)
  have hα : α = yoneda.map s ≫ j := by
    have heq := strongTrans_eq_of_modification_ofAlgSpace hco
    have h2 := congrArg homOfStrongTrans heq
    refine h2.trans ?_
    ext T w
    rfl
  -- The generic field point also factors through the selected open `V`.
  have hd_e : DenseRange (Points.map e) :=
    coarseOpenImmersion_points_denseRange Y V inferInstance e he
  obtain ⟨ψF, hψF, hmodψ⟩ :=
    genericChart_coarse_factorisation Y V e he hd_e inferInstance F r hgen
  have heφ : yoneda.map ψF ≫ e = yoneda.map φ ≫ j := by
    have heq1 := strongTrans_eq_of_modification_ofAlgSpace hmodψ
    have heq2 := strongTrans_eq_of_modification_ofAlgSpace hφmod
    have h2 := congrArg homOfStrongTrans (heq1.symm.trans heq2)
    refine h2.trans ?_
    ext T w
    rfl
  -- The representing scheme of `A ×_M V`, and a point of it over the generic points.
  let Q2 := he.rep.pullback j
  let qV : Q2 ⟶ V := he.rep.fst' j
  let qA : Q2 ⟶ A := he.rep.snd j
  have hqAopen : IsOpenImmersion qA := he.property_snd j
  have hpb2 : IsPullback (yoneda.map qV) (yoneda.map qA) e j := he.rep.isPullback' j
  have hqVopen : IsOpenImmersion qV := hj.property e (yoneda.map qA) qV hpb2.flip
  let θ : Spec (CommRingCat.of F) ⟶ Q2 := he.rep.lift' ψF φ heφ
  have hθV : θ ≫ qV = ψF := he.rep.lift'_fst ψF φ heφ
  have hθA : θ ≫ qA = φ := he.rep.lift'_snd ψF φ heφ
  let q2 : Q2 := θ (IsLocalRing.closedPoint F)
  have hq2V : qV q2 = genericPoint V := by
    have h := congrArg (fun m : Spec (CommRingCat.of F) ⟶ V =>
      m (IsLocalRing.closedPoint F)) hθV
    simp only [Scheme.Hom.comp_apply] at h
    exact h.trans hψF
  have hq2A : qA q2 = genericPoint A := by
    have h := congrArg (fun m : Spec (CommRingCat.of F) ⟶ A =>
      m (IsLocalRing.closedPoint F)) hθA
    simp only [Scheme.Hom.comp_apply] at h
    exact h.trans hφ
  -- The scheme `Q` representing `U ×_M V` (over the coarse map of `a`), with `ψ : Q ⟶ V`.
  obtain ⟨Q, aQ, ψ, haQopen, hpbQ, -, -⟩ := coarseGenericPullbackScheme_of_generic X Y U a
  haveI : IsOpenImmersion aQ := haQopen
  haveI : IsOpenImmersion qA := hqAopen
  haveI : IsOpenImmersion qV := hqVopen
  -- A lift of the residue-field point of `u` to `Q2`, through the open immersion `qA`.
  let gA : Spec (U.residueField u) ⟶ A := U.fromSpecResidueField u ≫ s
  have hgAclosed : gA (IsLocalRing.closedPoint ↥(U.residueField u)) = genericPoint A :=
    (congrArg s (Scheme.fromSpecResidueField_apply u
      (IsLocalRing.closedPoint ↥(U.residueField u)))).trans hsu
  have hrange : Set.range gA ⊆ Set.range qA := by
    rintro y ⟨p, rfl⟩
    have hp : p = IsLocalRing.closedPoint ↥(U.residueField u) := Subsingleton.elim _ _
    refine ⟨q2, ?_⟩
    rw [hp, hgAclosed, hq2A]
  let ℓ : Spec (U.residueField u) ⟶ Q2 := IsOpenImmersion.lift qA gA hrange
  have hℓA : ℓ ≫ qA = gA := IsOpenImmersion.lift_fac qA gA hrange
  have hℓclosed : ℓ (IsLocalRing.closedPoint ↥(U.residueField u)) = q2 := by
    have h := congrArg (fun m : Spec (U.residueField u) ⟶ A =>
      m (IsLocalRing.closedPoint ↥(U.residueField u))) hℓA
    simp only [Scheme.Hom.comp_apply] at h
    exact qA.isOpenEmbedding.injective (h.trans (hgAclosed.trans hq2A.symm))
  let gV : Spec (U.residueField u) ⟶ V := ℓ ≫ qV
  have hgVclosed : gV (IsLocalRing.closedPoint ↥(U.residueField u)) = genericPoint V := by
    show qV (ℓ (IsLocalRing.closedPoint ↥(U.residueField u))) = _
    rw [hℓclosed]
    exact hq2V
  -- The cone from `Spec κ(u)` to the pullback square for `Q`.
  have hcone : yoneda.map gV ≫ e =
      yoneda.map (U.fromSpecResidueField u) ≫ α := by
    rw [hα]
    calc yoneda.map gV ≫ e = yoneda.map ℓ ≫ (yoneda.map qV ≫ e) := by
          simp [gV, yoneda.map_comp, Category.assoc]
      _ = yoneda.map ℓ ≫ (yoneda.map qA ≫ j) := by rw [hpb2.w]
      _ = yoneda.map gA ≫ j := by
          rw [← hℓA]; simp [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (U.fromSpecResidueField u) ≫ (yoneda.map s ≫ j) := by
          simp [gA, yoneda.map_comp, Category.assoc]
  let liftQ : Spec (U.residueField u) ⟶ Q :=
    yoneda.preimage (hpbQ.lift (yoneda.map gV) (yoneda.map (U.fromSpecResidueField u)) hcone)
  have hψlift : liftQ ≫ ψ = gV := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hpbQ.lift_fst (yoneda.map gV) (yoneda.map (U.fromSpecResidueField u)) hcone
  have haQlift : liftQ ≫ aQ = U.fromSpecResidueField u := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hpbQ.lift_snd (yoneda.map gV) (yoneda.map (U.fromSpecResidueField u)) hcone
  let q : Q := liftQ (IsLocalRing.closedPoint ↥(U.residueField u))
  have hqU : aQ q = u :=
    (congrArg (fun m : Spec (U.residueField u) ⟶ U =>
      m (IsLocalRing.closedPoint ↥(U.residueField u))) haQlift).trans
      (Scheme.fromSpecResidueField_apply u (IsLocalRing.closedPoint ↥(U.residueField u)))
  have hqV' : ψ q = genericPoint V := by
    have h := congrArg (fun m : Spec (U.residueField u) ⟶ V =>
      m (IsLocalRing.closedPoint ↥(U.residueField u))) hψlift
    exact h.trans hgVclosed
  -- `ψ` is étale at `q`, by the generic gerbe lemma.
  have hψEt : Stacks.AlgebraicGeometry.EtaleAt ψ q :=
    coarseGenericPullbackEtaleAt_of_generic X Y U a ha Q aQ ψ hpbQ q hqV'
  -- Transfer étaleness from `ψ` to `s ∘ aQ` through `Q2`, then descend along `aQ`.
  let σ : Q ⟶ A := aQ ≫ s
  have hcone2 : yoneda.map ψ ≫ e = yoneda.map σ ≫ j := by
    calc yoneda.map ψ ≫ e = yoneda.map aQ ≫ α := hpbQ.w
      _ = yoneda.map σ ≫ j := by simp [σ, hα, yoneda.map_comp, Category.assoc]
  let χ : Q ⟶ Q2 := he.rep.lift' ψ σ hcone2
  have hχV : χ ≫ qV = ψ := he.rep.lift'_fst ψ σ hcone2
  have hχA : χ ≫ qA = σ := he.rep.lift'_snd ψ σ hcone2
  have hχEt : Stacks.AlgebraicGeometry.EtaleAt χ q :=
    Stacks.AlgebraicGeometry.etaleAt_of_comp_right χ qV (by rw [hχV]; exact hψEt)
      ((Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt qV).mp inferInstance _)
  have hσEt : Stacks.AlgebraicGeometry.EtaleAt σ q := by
    rw [← hχA]
    exact Stacks.AlgebraicGeometry.etaleAt_comp χ qA hχEt ((Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt qA).mp inferInstance _)
  have hsEt : Stacks.AlgebraicGeometry.EtaleAt s u := by
    have h := Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp
      aQ s q hσEt
    rwa [hqU] at h
  exact Stacks.AlgebraicGeometry.etaleAt_of_isPullback (IsPullback.of_hasPullback s φ) x hsEt

end HodgeAtoms.Stack
