module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.product_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.chart_map
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

/-- Complex points of a split torus over `ℂ` are families of units. -/
def torusPt (σ : Type) [Finite σ] :
    (𝟙_ (Over Sℂ) ⟶ (TauCeti.SplitTorus.groupScheme ℂ σ).X) ≃* (σ → ℂˣ) :=
  MulEquiv.trans
    { toFun := fun h => ClosedPointAction.baseIso.hom ≫ h
      invFun := fun h => ClosedPointAction.baseIso.inv ≫ h
      left_inv := fun h => by simp
      right_inv := fun h => by simp
      map_mul' := fun a b => MonObj.comp_mul _ _ _ }
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := σ))

theorem torusPt_apply (σ : Type) [Finite σ]
    (h : 𝟙_ (Over Sℂ) ⟶ (TauCeti.SplitTorus.groupScheme ℂ σ).X) (i : σ) :
    torusPt σ h i = TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := σ)
      (ClosedPointAction.baseIso.hom ≫ h) i := by
  rfl

theorem torusPt_powEnd (σ : Type) [Finite σ] (n : ℤ)
    (h : 𝟙_ (Over Sℂ) ⟶ (TauCeti.SplitTorus.groupScheme ℂ σ).X) (i : σ) :
    torusPt σ (h ≫ (TauCeti.SplitTorus.powEnd ℂ σ n).hom.hom) i = torusPt σ h i ^ n := by
  rw [torusPt_apply, torusPt_apply, ← Category.assoc]
  exact TauCeti.SplitTorus.schemePointsMulEquiv_powEnd n _ i

/-- The character `(t, b) ↦ t ^ a * b ^ c` of the rank-two torus, where `t` is the coordinate
indexed by `true` and `b` the one indexed by `false`. -/
def torusChar (a c : ℤ) : T₂ ⟶ T₁ :=
  TauCeti.SplitTorus.ofLinearMap ℂ
    (LinearMap.smulRight (LinearMap.proj (R := ℤ) (φ := fun _ : ULift.{0} (Fin 1) => ℤ) ⟨0⟩)
      (fun j : ULift.{0} Bool => cond j.down a c))

theorem torusPt_torusChar (a c : ℤ) (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) :
    torusPt (ULift.{0} (Fin 1)) (h ≫ (torusChar a c).hom.hom) ⟨0⟩ =
      torusPt (ULift.{0} Bool) h ⟨true⟩ ^ a * torusPt (ULift.{0} Bool) h ⟨false⟩ ^ c := by
  classical
  rw [torusPt_apply, ← Category.assoc, torusChar,
    TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap]
  simp only [torusPt_apply]
  rw [Finsupp.prod_fintype _ _ (fun _ => zpow_zero _),
    Fintype.prod_equiv Equiv.ulift _ (fun b : Bool =>
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} Bool)
        (ClosedPointAction.baseIso.hom ≫ h) ⟨b⟩ ^ (cond b a c)) (fun j => ?_),
    Fintype.prod_bool]
  · rfl
  · obtain ⟨b⟩ := j
    have h1 : (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{0} (Fin 1))
        (Finsupp.single ⟨0⟩ 1)) ⟨0⟩ = (1 : ℤ) := by
      rw [Finsupp.linearEquivFunOnFinite_apply, Finsupp.single_eq_same]
    have h2 : ∀ g : ULift.{0} Bool → ℤ,
        ((Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{0} Bool)).symm g) ⟨b⟩ = g ⟨b⟩ :=
      fun _ => rfl
    simp only [h2, LinearMap.coe_smulRight, LinearMap.coe_proj, Function.eval, h1,
      one_smul, Equiv.ulift_apply]

/-- The value of a global function at a complex point. -/
def ptEval {Z : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ Z) : Γ(Z.left, ⊤) →+* ℂ :=
  ((p.left : Sℂ ⟶ Z.left).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

theorem ptEval_apply {Z : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ Z) (f : Γ(Z.left, ⊤)) :
    ptEval p f = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((p.left : Sℂ ⟶ Z.left).appTop f) := by
  rfl

theorem ptEval_comp {Z W : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ Z) (g : Z ⟶ W) (f : Γ(W.left, ⊤)) :
    ptEval (p ≫ g) f = ptEval p (g.left.appTop f) := by
  rfl

/-- The coordinate function of a morphism to the affine line. -/
def a1Fun {Z : Over Sℂ} (g : Z ⟶ A1Over) : Γ(Z.left, ⊤) :=
  (g.left : Z.left ⟶ Spec (CommRingCat.of ℂ[X])).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X]))

/-- The coordinate of a complex point of the affine line. -/
def a1Coord (p : 𝟙_ (Over Sℂ) ⟶ A1Over) : ℂ := ptEval p (a1Fun (𝟙 _))

theorem a1Coord_comp {Z : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ Z) (g : Z ⟶ A1Over) :
    a1Coord (p ≫ g) = ptEval p (a1Fun g) := by
  rw [a1Coord, ptEval_comp]
  rfl

theorem a1_point_ext {p q : 𝟙_ (Over Sℂ) ⟶ A1Over} (h : a1Coord p = a1Coord q) : p = q := by
  have hC : ∀ r : 𝟙_ (Over Sℂ) ⟶ A1Over,
      CommRingCat.ofHom (algebraMap ℂ ℂ[X]) ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
        (r.left : Sℂ ⟶ Spec (CommRingCat.of ℂ[X])).appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    intro r
    have hr : (r.left : Sℂ ⟶ Spec (CommRingCat.of ℂ[X])) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])) = 𝟙 Sℂ := Over.w r
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Scheme.Hom.comp_appTop, hr, Scheme.Hom.id_appTop, Category.comp_id]
  apply Over.OverMorphism.ext
  have key : ∀ f g : Sℂ ⟶ Spec (CommRingCat.of ℂ[X]), f.appTop = g.appTop → f = g :=
    fun _ _ e => ext_of_isAffine e
  refine key p.left q.left ?_
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    exact congrArg (fun φ => φ.hom c) ((hC p).trans (hC q).symm)
  · apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
    exact h

/-- The morphism to the affine line with a given coordinate function. -/
def a1Of (Z : Over Sℂ) (f : Γ(Z.left, ⊤)) : Z ⟶ A1Over :=
  Over.homMk (Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Z.hom : Z.left ⟶ Sℂ).appTop).hom f))) (by
    have h : CommRingCat.ofHom (algebraMap ℂ ℂ[X]) ≫ CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Z.hom : Z.left ⟶ Sℂ).appTop).hom f) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Z.hom : Z.left ⟶ Sℂ).appTop := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      exact Polynomial.eval₂_C _ _
    have h1 : (Sℂ).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv = 𝟙 _ := by
      rw [← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    change (Z.left.toSpecΓ ≫ Spec.map _) ≫ Spec.map _ = Z.hom
    rw [Category.assoc, ← Spec.map_comp, h, Spec.map_comp,
      ← Scheme.toSpecΓ_naturality_assoc, h1, Category.comp_id])

theorem a1Fun_a1Of (Z : Over Sℂ) (f : Γ(Z.left, ⊤)) : a1Fun (a1Of Z f) = f := by
  let e : CommRingCat.of ℂ[X] ⟶ Γ(Z.left, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Z.hom : Z.left ⟶ Sℂ).appTop).hom f)
  have h : (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫ (Z.left.toSpecΓ ≫ Spec.map e).appTop =
      e := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Scheme.toSpecΓ_appTop, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun φ => φ.hom (Polynomial.X : ℂ[X])) h).trans ?_
  exact Polynomial.eval₂_X _ _

theorem a1Coord_jT (t : 𝟙_ (Over Sℂ) ⟶ (T₁).X) :
    a1Coord (t ≫ jT) = (torusPt (ULift.{0} (Fin 1)) t ⟨0⟩ : ℂ) := by
  have hb : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 Sℂ := by
    have := Over.w (ClosedPointAction.baseIso (R := ℂ)).hom
    have h2 : (Sℂ ↘ Sℂ) = 𝟙 Sℂ := by
      change Spec.map (𝟙 _) = 𝟙 _
      exact Spec.map_id _
    exact (Category.comp_id _).symm.trans (this.trans h2)
  have ht : (t ≫ jT).left = Spec.map (CommRingCat.ofHom (Polynomial.aeval
      ((torusPt (ULift.{0} (Fin 1)) t ⟨0⟩ : ℂˣ) : ℂ)).toRingHom) := by
    rw [torusPt_apply, ← jT_left_of_point, Over.comp_left, Over.comp_left, hb]
    exact (congrArg (· ≫ jT.left) (Category.id_comp (t.left : Sℂ ⟶ (T₁).X.left))).symm
  rw [a1Coord_comp]
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
    (((t ≫ jT).left : Sℂ ⟶ Spec (CommRingCat.of ℂ[X])).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X])))) = _
  rw [ht]
  refine (congrArg (fun φ => φ.hom (Polynomial.X : ℂ[X]))
    (show (Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.aeval
          ((torusPt (ULift.{0} (Fin 1)) t ⟨0⟩ : ℂˣ) : ℂ)).toRingHom)).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
        CommRingCat.ofHom (Polynomial.aeval
          ((torusPt (ULift.{0} (Fin 1)) t ⟨0⟩ : ℂˣ) : ℂ)).toRingHom by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc])).trans ?_
  exact Polynomial.aeval_X _

/-- A function pulled back into a basic open is a unit. -/
theorem isUnit_appTop_of_mem {Z W : Scheme.{0}} (φ : Z ⟶ W) (b : Γ(W, ⊤))
    (h : ∀ z, φ z ∈ W.basicOpen b) : IsUnit (φ.appTop b) := by
  refine Z.toRingedSpace.isUnit_of_isUnit_germ ⊤ (φ.appTop b) fun x _ => ?_
  have hx : x ∈ Z.basicOpen (φ.appTop b) := by
    rw [← Scheme.preimage_basicOpen_top]
    exact h x
  exact (Z.mem_basicOpen_top _ x).mp hx

/-- The coordinate of the affine line is invertible on the torus. -/
theorem isUnit_a1Fun_jT {Z : Over Sℂ} (t : Z ⟶ (T₁).X) : IsUnit (a1Fun (t ≫ jT)) := by
  have h1 : IsUnit (jT.left.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X]))) := by
    refine isUnit_appTop_of_mem (W := Spec (CommRingCat.of ℂ[X])) jT.left _ fun z => ?_
    refine (congrArg (fun V : (Spec (CommRingCat.of ℂ[X])).Opens => jT.left z ∈ V)
      (basicOpen_eq_of_affine (R := CommRingCat.of ℂ[X]) (Polynomial.X : ℂ[X]))).mpr ?_
    have hz : jT.left z ∈ Set.range jT.left := ⟨z, rfl⟩
    rw [range_jT_left] at hz
    exact hz
  exact h1.map t.left.appTop.hom

/-- A nowhere vanishing function, as a morphism to the rank-one torus. -/
def unitToTorus (Z : Over Sℂ) (f : Γ(Z.left, ⊤)) (hf : IsUnit f) : Z ⟶ (T₁).X :=
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  have h : Set.range (a1Of Z f).left ⊆ Set.range jT.left := by
    let g : Z.left ⟶ Spec (CommRingCat.of ℂ[X]) := (a1Of Z f).left
    have hpre : g ⁻¹ᵁ (Spec (CommRingCat.of ℂ[X])).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X])) = ⊤ := by
      rw [Scheme.preimage_basicOpen_top]
      change Z.left.basicOpen (a1Fun (a1Of Z f)) = ⊤
      rw [a1Fun_a1Of]
      exact Scheme.basicOpen_of_isUnit _ hf
    rintro _ ⟨z, rfl⟩
    have hz : g z ∈ (Spec (CommRingCat.of ℂ[X])).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X])) := by
      change z ∈ g ⁻¹ᵁ (Spec (CommRingCat.of ℂ[X])).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ[X])).inv (Polynomial.X : ℂ[X]))
      rw [hpre]
      trivial
    rw [range_jT_left]
    exact (congrArg (fun U : (Spec (CommRingCat.of ℂ[X])).Opens => g z ∈ U)
      (basicOpen_eq_of_affine (R := CommRingCat.of ℂ[X]) (Polynomial.X : ℂ[X]))).mp hz
  Over.homMk (IsOpenImmersion.lift jT.left (a1Of Z f).left h) (by
    have hj : jT.left ≫ (A1Over).hom = (T₁).X.hom := Over.w jT
    rw [← hj, IsOpenImmersion.lift_fac_assoc]
    exact Over.w (a1Of Z f))

theorem unitToTorus_jT (Z : Over Sℂ) (f : Γ(Z.left, ⊤)) (hf : IsUnit f) :
    unitToTorus Z f hf ≫ jT = a1Of Z f := by
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

theorem smooth_torus_one : Smooth (T₁).X.hom := by
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  have : Smooth (A1Over).hom := smooth_A1Over
  have hj : jT.left ≫ (A1Over).hom = (T₁).X.hom := Over.w jT
  rw [← hj]
  infer_instance

theorem smooth_torus_two : Smooth (T₂).X.hom :=
  (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g h => by
    simpa using h

theorem smooth_tensor_hom (A B : Over Sℂ) [Smooth A.hom] [Smooth B.hom] : Smooth (A ⊗ B).hom := by
  have : Smooth (pullback.fst A.hom B.hom) := inferInstance
  change Smooth (pullback.fst A.hom B.hom ≫ A.hom)
  infer_instance

/-- Morphisms from a smooth scheme over `ℂ` agree when they agree on complex points. -/
theorem hom_ext_points {Z X : Over Sℂ} [Smooth Z.hom] [IsSeparated X.hom] [LocallyOfFiniteType X.hom]
    (f g : Z ⟶ X) (h : ∀ p : 𝟙_ (Over Sℂ) ⟶ Z, p ≫ f = p ≫ g) : f = g := by
  have : IsReduced Z.left :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (Z.hom : Z.left ⟶ Sℂ)
  exact Stacks.Varieties.overHom_ext_of_points f g h

/-- Morphisms on two open pieces covering a smooth scheme glue when they agree on the common
complex points. -/
theorem exists_hom_of_immersions {Z X W₁ W₂ : Over Sℂ} [Smooth Z.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] (i : W₁ ⟶ Z) (j : W₂ ⟶ Z) [IsOpenImmersion i.left]
    [IsOpenImmersion j.left] (h : Set.range i.left ∪ Set.range j.left = Set.univ)
    (f : W₁ ⟶ X) (g : W₂ ⟶ X)
    (hfg : ∀ (p : 𝟙_ (Over Sℂ) ⟶ W₁) (q : 𝟙_ (Over Sℂ) ⟶ W₂), p ≫ i = q ≫ j → p ≫ f = q ≫ g) :
    ∃ u : Z ⟶ X, i ≫ u = f ∧ j ≫ u = g := by
  let U : Z.left.Opens := Scheme.Hom.opensRange i.left
  let V : Z.left.Opens := Scheme.Hom.opensRange j.left
  have hUV : U ⊔ V = ⊤ := by
    apply TopologicalSpace.Opens.ext
    exact h
  let eU : W₁.left ≅ U.toScheme := Scheme.Hom.isoOpensRange i.left
  let eV : W₂.left ≅ V.toScheme := Scheme.Hom.isoOpensRange j.left
  have heU : eU.hom ≫ U.ι = i.left := Scheme.Hom.isoOpensRange_hom_ι i.left
  have heV : eV.hom ≫ V.ι = j.left := Scheme.Hom.isoOpensRange_hom_ι j.left
  have heU' : eU.inv ≫ i.left = U.ι := by rw [← heU, Iso.inv_hom_id_assoc]
  have heV' : eV.inv ≫ j.left = V.ι := by rw [← heV, Iso.inv_hom_id_assoc]
  let a : openScheme Z (U ⊓ V) ⟶ openScheme Z U :=
    Over.homMk (Z.left.homOfLE (inf_le_left : U ⊓ V ≤ U)) (by
      change Z.left.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι ≫ Z.hom = (U ⊓ V).ι ≫ Z.hom
      rw [Scheme.homOfLE_ι_assoc])
  let b : openScheme Z (U ⊓ V) ⟶ openScheme Z V :=
    Over.homMk (Z.left.homOfLE (inf_le_right : U ⊓ V ≤ V)) (by
      change Z.left.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ V.ι ≫ Z.hom = (U ⊓ V).ι ≫ Z.hom
      rw [Scheme.homOfLE_ι_assoc])
  let iU : openScheme Z U ⟶ W₁ := Over.homMk eU.inv (by
    have hi : i.left ≫ Z.hom = W₁.hom := Over.w i
    change eU.inv ≫ W₁.hom = U.ι ≫ Z.hom
    rw [← hi, ← Category.assoc, heU'])
  let iV : openScheme Z V ⟶ W₂ := Over.homMk eV.inv (by
    have hj : j.left ≫ Z.hom = W₂.hom := Over.w j
    change eV.inv ≫ W₂.hom = V.ι ≫ Z.hom
    rw [← hj, ← Category.assoc, heV'])
  have hiU : iU ≫ i = openInclusion Z U := Over.OverMorphism.ext heU'
  have hiV : iV ≫ j = openInclusion Z V := Over.OverMorphism.ext heV'
  have : Smooth (openScheme Z (U ⊓ V)).hom := by
    change Smooth ((U ⊓ V).ι ≫ Z.hom)
    infer_instance
  have hab : a ≫ iU ≫ f = b ≫ iV ≫ g := by
    refine hom_ext_points _ _ fun p => ?_
    have := hfg (p ≫ a ≫ iU) (p ≫ b ≫ iV) (by
      simp only [Category.assoc, hiU, hiV]
      congr 1
      apply Over.OverMorphism.ext
      change Z.left.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι =
        Z.left.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ V.ι
      rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    simpa only [Category.assoc] using this
  obtain ⟨k, hU, hV⟩ := exists_hom_of_two_opens U V hUV (eU.inv ≫ f.left) (eV.inv ≫ g.left)
    (congrArg Over.Hom.left hab)
  have hik : i.left ≫ k = f.left := by
    rw [← heU, Category.assoc, hU, Iso.hom_inv_id_assoc]
  have hjk : j.left ≫ k = g.left := by
    rw [← heV, Category.assoc, hV, Iso.hom_inv_id_assoc]
  have hk : k ≫ X.hom = Z.hom := by
    refine Scheme.hom_ext_of_forall _ _ fun x => ?_
    have hx : x ∈ U ⊔ V := hUV ▸ trivial
    rcases hx with hx | hx
    · refine ⟨U, hx, ?_⟩
      have hf : f.left ≫ X.hom = W₁.hom := Over.w f
      have hi : i.left ≫ Z.hom = W₁.hom := Over.w i
      rw [← Category.assoc, hU, Category.assoc, hf, ← hi, ← Category.assoc, heU']
    · refine ⟨V, hx, ?_⟩
      have hg : g.left ≫ X.hom = W₂.hom := Over.w g
      have hj : j.left ≫ Z.hom = W₂.hom := Over.w j
      rw [← Category.assoc, hV, Category.assoc, hg, ← hj, ← Category.assoc, heV']
  exact ⟨Over.homMk k hk, Over.OverMorphism.ext hik, Over.OverMorphism.ext hjk⟩

/-- Pairing complex points of two complex schemes is continuous. -/
theorem continuous_liftPt (A B : Over Sℂ) :
    Continuous fun p : ComplexPoint A × ComplexPoint B =>
      (lift (C := Over Sℂ) p.1 p.2 : ComplexPoint (A ⊗ B)) := by
  obtain ⟨e, h1, h2⟩ := exceptionalAnalyticCharts_productPoints
    (fQ := (A ⊗ B).hom) (IsPullback.of_hasPullback A.hom B.hom) rfl
  have : (fun p : ComplexPoint A × ComplexPoint B =>
      (lift (C := Over Sℂ) p.1 p.2 : ComplexPoint (A ⊗ B))) = e.symm := by
    funext p
    refine (e.symm_apply_eq.mpr ?_).symm
    refine Prod.ext ?_ ?_
    · rw [h1]
      exact (lift_fst p.1 p.2).symm
    · rw [h2]
      exact (lift_snd p.1 p.2).symm
  rw [this]
  exact e.symm.continuous

end HodgeAtoms.SeidelVarietyHelpers
