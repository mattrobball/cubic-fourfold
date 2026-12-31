module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_pullback_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Replace the `.base` of a CoGrothendieck arrow along an equality `hb : k.base = b`, yielding an
equal arrow whose `.base` is definitionally `b`. -/
def arrowWithBase {S : StackInGroupoids.{0}}
    {x y : S.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) {b : x.base ⟶ y.base}
    (hb : k.base = b) : x ⟶ y :=
  ⟨b, k.fiber ≫ eqToHom (congrArg (fun f : x.base ⟶ y.base =>
    (S.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y.fiber) hb)⟩

/-- `arrowWithBase` produces an arrow equal to the original arrow. -/
theorem arrowWithBase_eq {S : StackInGroupoids.{0}}
    {x y : S.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) {b : x.base ⟶ y.base}
    (hb : k.base = b) : arrowWithBase k hb = k := by
  cases k with | mk bk fk =>
  dsimp only at hb
  subst hb
  simp [arrowWithBase]

/-- Pulling back a representable étale surjective scheme chart `a : schemeStack S ⟶ X` along any
scheme map `t : schemeStack T ⟶ X` gives a scheme `P`, an étale surjective map `q : P ⟶ T`, and a
map `r : P ⟶ S` with a 2-isomorphism `r ≫ a ≅ q ≫ t`. -/
private theorem exists_scheme_pullback_of_etale_surj {X : StackInGroupoids.{0}}
    {S T : Scheme.{0}}
    (a : StackInGroupoids.Hom (schemeStack S) X)
    (haEt : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (t : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (P : Scheme.{0}) (q : P ⟶ T) (r : P ⟶ S) (_ : Etale q) (_ : Surjective q),
      Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp a) ((schemeStackMap q).vcomp t)) := by
  obtain ⟨R, hREt⟩ := haEt.2.2 T t
  obtain ⟨R', hR'S⟩ := haSurj.2.2 T t
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R R'
  obtain ⟨π_R, hπ_et⟩ := (holdsViaSome_iff_exists R.toBase).mp hREt
  have hEvery : HoldsViaEvery @Surjective R'.toBase :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R'.isAlgebraicSpace R'.toBase).mp hR'S
  have hqSurj : Surjective (yoneda.preimage (π_R.a ≫ R.toBase)) := by
    have h1 := (holdsViaEvery_iff_forall R'.toBase).mp hEvery
      ⟨π_R.U, π_R.a ≫ φ.hom, π_R.isEtaleAtlas.comp_iso φ⟩
    rwa [Category.assoc, hφ] at h1
  let q : π_R.U ⟶ T := yoneda.preimage (π_R.a ≫ R.toBase)
  let r_st : (schemeStack π_R.U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    (ofPresheafHom π_R.a) ≫ R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} a t
  let r : π_R.U ⟶ S := yoneda.preimage (homOfStrongTrans r_st)
  have hr_map : (schemeStackMap r : (schemeStack π_R.U).toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) = r_st := by
    apply strongTrans_eq_of_pt; intro W y; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  have hq_map : (schemeStackMap q : (schemeStack π_R.U).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor) = ofPresheafHom (π_R.a ≫ R.toBase) := by
    apply strongTrans_eq_of_pt; intro W y; rw [schemeStackMap_def, yoneda.map_preimage]
  have hq_comp : ofPresheafHom (π_R.a ≫ R.toBase) =
      (ofPresheafHom π_R.a : (schemeStack π_R.U).toSchPseudofunctor ⟶ _) ≫
        ofPresheafHom R.toBase := by
    apply strongTrans_eq_of_pt; intro W y; rfl
  let aL : (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor := a
  let tL : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor := t
  let α : (schemeStackMap r : _ ⟶ _) ≫ aL ≅ (schemeStackMap q : _ ⟶ _) ≫ tL :=
    Bicategory.whiskerRightIso (eqToIso hr_map) aL ≪≫
      α_ (ofPresheafHom π_R.a)
        (R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} a t) aL ≪≫
      Bicategory.whiskerLeftIso (ofPresheafHom π_R.a)
        (α_ R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{1, 0} a t) aL ≪≫
          Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
            (TauCeti.Stack.twoFiberProduct.iso.{1, 0} a t) ≪≫
          (α_ R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a t) tL).symm ≪≫
          Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase tL) ≪≫
      (α_ (ofPresheafHom π_R.a) (ofPresheafHom R.toBase) tL).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso (hq_comp.symm.trans hq_map.symm)) tL
  exact ⟨π_R.U, q, r, hπ_et, hqSurj, ⟨α⟩⟩

/-- Cancellation of 2-Cartesian squares: given a right 2-Cartesian square and an outer 2-Cartesian
square with the same bottom-right corner, the outer apex lifts to the middle apex forming a left
2-Cartesian square and a 2-isomorphism on the top edge. -/
private theorem exists_lift_twoCart_cancel
    {A B C M T_tot T_base : StackInGroupoids.{0}}
    {fam : StackInGroupoids.Hom A B}
    {toBaseA : StackInGroupoids.Hom B M}
    {toTotalA : StackInGroupoids.Hom A T_tot}
    {πL : StackInGroupoids.Hom C M}
    {toTotL : StackInGroupoids.Hom C T_tot}
    {pBase : StackInGroupoids.Hom M T_base}
    {famL : StackInGroupoids.Hom T_tot T_base}
    (hRight : IsTwoCartesian toTotL πL famL pBase)
    (hOuter : IsTwoCartesian toTotalA fam famL (toBaseA.vcomp pBase)) :
    ∃ toCurve : StackInGroupoids.Hom A C,
      IsTwoCartesian toCurve fam πL toBaseA ∧
      Nonempty (@Iso (A.toSchPseudofunctor ⟶ T_tot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (toCurve.vcomp toTotL) toTotalA) := by
  obtain ⟨β, hβ⟩ := exists_twoCartesianCell
    (A := C) (B := M) (C := T_tot) (D := T_base)
    (top := πL) (left := toTotL) (right := pBase) (bottom := famL)
    (isTwoCartesian_swap hRight)
  obtain ⟨ρ, hρ⟩ := exists_twoCartesianCell
    (A := A) (B := B) (C := T_tot) (D := T_base)
    (top := fam) (left := toTotalA) (right := toBaseA.vcomp pBase) (bottom := famL)
    (isTwoCartesian_swap hOuter)
  let eA : B.toSchPseudofunctor ⟶ M.toSchPseudofunctor := toBaseA
  let cFam : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor := fam
  let pB : M.toSchPseudofunctor ⟶ T_base.toSchPseudofunctor := pBase
  let fL : T_tot.toSchPseudofunctor ⟶ T_base.toSchPseudofunctor := famL
  let tA : A.toSchPseudofunctor ⟶ T_tot.toSchPseudofunctor := toTotalA
  let θ : (cFam ≫ eA) ≫ pB ≅ tA ≫ fL := α_ cFam eA pB ≪≫ ρ
  obtain ⟨toCurve, γ_inv, ε₁, hcoh⟩ := exists_lift_of_withCell hβ (cFam ≫ eA) tA θ
  let γ : cFam ≫ eA ≅ toCurve ≫ (πL : C.toSchPseudofunctor ⟶ M.toSchPseudofunctor) := γ_inv.symm
  have hcancel_coh : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : A.toSchPseudofunctor.obj V),
      (pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
        cellAt β.hom V ((toCurve.app V).toFunctor.obj x) ≫
        (fL.app V).toFunctor.map (cellAt ε₁.hom V x) =
      cellAt (𝟙 (eA ≫ pB)) V ((cFam.app V).toFunctor.obj x) ≫ cellAt ρ.hom V x := by
    intro V x
    have hc := (hcoh V x).symm
    have hinv : cellAt γ.hom V x ≫ cellAt γ_inv.hom V x = 𝟙 _ :=
      congrArg (fun m => cellAt m V x) γ_inv.inv_hom_id
    have hmap_inv : (pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
        (pB.app V).toFunctor.map (cellAt γ_inv.hom V x) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, hinv, CategoryTheory.Functor.map_id]
    have hθ : cellAt θ.hom V x = cellAt ρ.hom V x := by
      change 𝟙 _ ≫ cellAt ρ.hom V x = cellAt ρ.hom V x
      exact Category.id_comp _
    have hid : cellAt (𝟙 (eA ≫ pB)) V ((cFam.app V).toFunctor.obj x) = 𝟙 _ := rfl
    have hcalc : (pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt β.hom V ((toCurve.app V).toFunctor.obj x) ≫
          (fL.app V).toFunctor.map (cellAt ε₁.hom V x) = cellAt θ.hom V x :=
      (congrArg ((pB.app V).toFunctor.map (cellAt γ.hom V x) ≫ ·) hc).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ cellAt θ.hom V x) hmap_inv).trans (Category.id_comp _)))
    exact hcalc.trans (hθ.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ cellAt ρ.hom V x) hid.symm)))
  have hwc := withCell_cancel hβ hρ (𝟙 (eA ≫ pB)) ε₁.hom γ hcancel_coh
  exact ⟨toCurve, isTwoCartesian_swap (isTwoCartesian_of_withCell hwc), ⟨ε₁⟩⟩

/-- Two scheme pullbacks of a morphism of stacks along the same scheme chart are canonically
isomorphic over that scheme chart, compatibly with the top maps to the source stack. -/
private theorem schemeIso_of_twoCart_same_bottom {A₁ A₂ C : Scheme.{0}} {B D : StackInGroupoids.{0}}
    {top₁ : StackInGroupoids.Hom (schemeStack A₁) B}
    {top₂ : StackInGroupoids.Hom (schemeStack A₂) B}
    {f₁ : A₁ ⟶ C} {f₂ : A₂ ⟶ C}
    {right : StackInGroupoids.Hom B D}
    {bottom : StackInGroupoids.Hom (schemeStack C) D}
    (h₁ : IsTwoCartesian top₁ (schemeStackMap f₁) right bottom)
    (h₂ : IsTwoCartesian top₂ (schemeStackMap f₂) right bottom) :
    ∃ e : A₁ ≅ A₂, e.hom ≫ f₂ = f₁ ∧
      Nonempty (@Iso ((schemeStack A₁).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((schemeStackMap e.hom).vcomp top₂) top₁) := by
  obtain ⟨c₁, hL₁⟩ := h₁.exists_lift_isEquivalence
  obtain ⟨c₂, hL₂⟩ := h₂.exists_lift_isEquivalence
  let L₁ := TauCeti.Stack.twoFiberProduct.lift.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  let L₂ := TauCeti.Stack.twoFiberProduct.lift.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₁.app c).toFunctor.IsEquivalence := fun c => hL₁ c.as
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₂.app c).toFunctor.IsEquivalence := fun c => hL₂ c.as
  let E₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₁
  let E₂ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₂
  let φ : (schemeStack A₁).toSchPseudofunctor ⟶ (schemeStack A₂).toSchPseudofunctor :=
    E₁.hom ≫ E₂.inv
  let ψ : (schemeStack A₂).toSchPseudofunctor ⟶ (schemeStack A₁).toSchPseudofunctor :=
    E₂.hom ≫ E₁.inv
  let eHom : A₁ ⟶ A₂ := yoneda.preimage (homOfStrongTrans φ)
  let eInv : A₂ ⟶ A₁ := yoneda.preimage (homOfStrongTrans ψ)
  have hφ : (schemeStackMap eHom : (schemeStack A₁).toSchPseudofunctor ⟶ _) = φ := by
    apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  have hψ : (schemeStackMap eInv : (schemeStack A₂).toSchPseudofunctor ⟶ _) = ψ := by
    apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  have hschemeInj : ∀ {X Y : Scheme.{0}} {u v : X ⟶ Y},
      schemeStackMap u = schemeStackMap v → u = v := by
    intro X Y u v huv
    apply yoneda.map_injective
    have hmap : ∀ {X' Y' : Scheme.{0}} (w : X' ⟶ Y'),
        homOfStrongTrans (schemeStackMap w) = yoneda.map w := by
      intro X' Y' w; ext S x; rw [schemeStackMap_def]; rfl
    rw [← hmap u, ← hmap v, huv]
  have hφψ : φ ≫ ψ ≅ 𝟙 (schemeStack A₁).toSchPseudofunctor :=
    (α_ E₁.hom E₂.inv (E₂.hom ≫ E₁.inv)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom ((α_ E₂.inv E₂.hom E₁.inv).symm ≪≫
        Bicategory.whiskerRightIso E₂.counit E₁.inv ≪≫ λ_ E₁.inv) ≪≫
      E₁.unit.symm
  have hψφ : ψ ≫ φ ≅ 𝟙 (schemeStack A₂).toSchPseudofunctor :=
    (α_ E₂.hom E₁.inv (E₁.hom ≫ E₂.inv)) ≪≫
      Bicategory.whiskerLeftIso E₂.hom ((α_ E₁.inv E₁.hom E₂.inv).symm ≪≫
        Bicategory.whiskerRightIso E₁.counit E₂.inv ≪≫ λ_ E₂.inv) ≪≫
      E₂.unit.symm
  have heHomInv : eHom ≫ eInv = 𝟙 A₁ := hschemeInj
    ((schemeStackMap_comp_eq eHom eInv).trans
      ((congrArg₂ (· ≫ ·) hφ hψ).trans
        ((hom_schemeStack_eq_of_iso hφψ).trans (by
          apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def]; rfl))))
  have heInvHom : eInv ≫ eHom = 𝟙 A₂ := hschemeInj
    ((schemeStackMap_comp_eq eInv eHom).trans
      ((congrArg₂ (· ≫ ·) hψ hφ).trans
        ((hom_schemeStack_eq_of_iso hψφ).trans (by
          apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def]; rfl))))
  let e : A₁ ≅ A₂ := ⟨eHom, eInv, heHomInv, heInvHom⟩
  let fstP : TauCeti.Stack.twoFiberProduct.{1, 0} right bottom ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} right bottom
  let sndP : TauCeti.Stack.twoFiberProduct.{1, 0} right bottom ⟶ (schemeStack C).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} right bottom
  have h1Snd : E₁.hom ≫ sndP ≅ schemeStackMap f₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  have h2Snd : E₂.hom ≫ sndP ≅ schemeStackMap f₂ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  have h2SndInv : E₂.inv ≫ schemeStackMap f₂ ≅ sndP :=
    Bicategory.whiskerLeftIso E₂.inv h2Snd.symm ≪≫ (α_ E₂.inv E₂.hom sndP).symm ≪≫
      Bicategory.whiskerRightIso E₂.counit sndP ≪≫ λ_ sndP
  have hcompSnd : φ ≫ schemeStackMap f₂ ≅ schemeStackMap f₁ :=
    α_ E₁.hom E₂.inv (schemeStackMap f₂) ≪≫ Bicategory.whiskerLeftIso E₁.hom h2SndInv ≪≫ h1Snd
  have hf_eq : e.hom ≫ f₂ = f₁ := by
    apply hschemeInj; rw [schemeStackMap_comp_eq, hφ]
    exact hom_schemeStack_eq_of_iso hcompSnd
  have h1Fst : E₁.hom ≫ fstP ≅ top₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} right bottom top₁ (schemeStackMap f₁) c₁
  have h2Fst : E₂.hom ≫ fstP ≅ top₂ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} right bottom top₂ (schemeStackMap f₂) c₂
  have h2FstInv : E₂.inv ≫ top₂ ≅ fstP :=
    Bicategory.whiskerLeftIso E₂.inv h2Fst.symm ≪≫ (α_ E₂.inv E₂.hom fstP).symm ≪≫
      Bicategory.whiskerRightIso E₂.counit fstP ≪≫ λ_ fstP
  let top₂L : (schemeStack A₂).toSchPseudofunctor ⟶ B.toSchPseudofunctor := top₂
  have htopIso : (schemeStackMap e.hom : (schemeStack A₁).toSchPseudofunctor ⟶ _) ≫ top₂L ≅ top₁ :=
    Bicategory.whiskerRightIso
        (eqToIso (show (schemeStackMap e.hom : (schemeStack A₁).toSchPseudofunctor ⟶
          (schemeStack A₂).toSchPseudofunctor) = φ from hφ))
        top₂L ≪≫
      α_ E₁.hom E₂.inv top₂L ≪≫ Bicategory.whiskerLeftIso E₁.hom h2FstInv ≪≫ h1Fst
  exact ⟨e, hf_eq, ⟨htopIso⟩⟩

/-- Global étale surjective chart of `C` simultaneously carrying a prestable nodal curve structure
over an étale atlas of `M` and compatible morphisms to fixed étale surjective ambient charts `T_Y`
and `T_{Y'}`. -/
private theorem exists_nodal_atlas_two_ambient
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (hM : IsSeparatedDMFiniteType M)
    (ambient other : GWSmoothingAmbient π)
    {T_Y : Over Ground} (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    (htY_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    (htY_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y.left)
    {T_Y' : Over Ground} (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    (htY'_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y'.left)
    (htY'_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y'.left) :
    ∃ (T_M : Scheme.{0}) (t_M : StackInGroupoids.Hom (schemeStack T_M) M.X)
      (T_C : Scheme.{0}) (fam : T_C ⟶ T_M) (_ : PrestableFamily fam)
      (t_C : StackInGroupoids.Hom (schemeStack T_C) C.X)
      (T_C2 : Scheme.{0}) (g2 : T_C2 ⟶ T_C) (_ : Etale g2) (_ : Surjective g2)
      (r : T_C2 ⟶ T_Y.left) (r' : T_C2 ⟶ T_Y'.left),
      IsTwoCartesian t_C (schemeStackMap fam) π.left t_M ∧
      IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap g2).vcomp t_C) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) ((schemeStackMap g2).vcomp t_C) ∧
      Nonempty (@Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp t_Y.left)
        (((schemeStackMap g2).vcomp t_C).vcomp ambient.toTotal.left)) ∧
      Nonempty (@Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ other.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r').vcomp t_Y'.left)
        (((schemeStackMap g2).vcomp t_C).vcomp other.toTotal.left)) := by
  obtain ⟨M₀, a_M, haM_et, haM_surj⟩ := hM.1.exists_etale_atlas
  obtain ⟨T_M, q_M, r_M, hqM_et, hqM_surj, ⟨α_M⟩⟩ :=
    exists_scheme_pullback_of_etale_surj ambient.chart.toBase ambient.etale ambient.covers
      (a_M.vcomp ambient.toBase.left)
  have : Etale q_M := hqM_et
  have : Surjective q_M := hqM_surj
  let t_M : StackInGroupoids.Hom (schemeStack T_M) M.X := (schemeStackMap q_M).vcomp a_M
  have htM_et : IsRepresentableWith (HoldsViaSome @Etale) t_M :=
    compositionRepresentableEtale (schemeStackMap q_M) a_M
      (schemeMap_isRepresentableWith q_M inferInstance) haM_et
  have htM_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_M :=
    compositionRepresentableSurjective (schemeStackMap q_M) a_M
      (schemeMap_isRepresentableWith q_M inferInstance)
      (schemeMap_isRepresentableWith q_M inferInstance) haM_surj
  let T_C : Scheme.{0} := pullback ambient.chart.family r_M
  let fam : T_C ⟶ T_M := pullback.snd ambient.chart.family r_M
  let toAmbCurve : T_C ⟶ ambient.chart.curve := pullback.fst ambient.chart.family r_M
  have hpb_C : IsPullback toAmbCurve fam ambient.chart.family r_M :=
    IsPullback.of_hasPullback ambient.chart.family r_M
  have : PrestableFamily ambient.chart.family := ambient.chart.prestable
  have hpre : PrestableFamily fam := PrestableFamily.of_isPullback hpb_C
  have hchart_cart : IsTwoCartesian ambient.chart.toCurve (schemeStackMap ambient.chart.family)
      ambient.family.left ambient.chart.toBase :=
    ⟨ambient.chart.cartesian.square, ambient.chart.cartesian.apex_eq,
      ambient.chart.cartesian.fst_heq, ambient.chart.cartesian.snd_heq⟩
  have hpaste_C : IsTwoCartesian ((schemeStackMap toAmbCurve).vcomp ambient.chart.toCurve)
      (schemeStackMap fam) ambient.family.left ((schemeStackMap r_M).vcomp ambient.chart.toBase) :=
    isTwoCartesian_paste_left hchart_cart (schemePullbackIsTwoCartesian hpb_C) rfl rfl
  let qMs : (schemeStack T_M).toSchPseudofunctor ⟶ (schemeStack M₀).toSchPseudofunctor :=
    schemeStackMap q_M
  let aMs : (schemeStack M₀).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := a_M
  let toBs : M.X.toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor := ambient.toBase.left
  let α_M' : @Iso ((schemeStack T_M).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r_M).vcomp ambient.chart.toBase) (t_M.vcomp ambient.toBase.left) :=
    α_M ≪≫ (α_ qMs aMs toBs).symm
  have houter_C : IsTwoCartesian ((schemeStackMap toAmbCurve).vcomp ambient.chart.toCurve)
      (schemeStackMap fam) ambient.family.left (t_M.vcomp ambient.toBase.left) :=
    isTwoCartesian_of_iso_bottom α_M' hpaste_C
  obtain ⟨t_C, htC_cart, -⟩ := exists_lift_twoCart_cancel ambient.cartesian houter_C
  have htC_et : IsRepresentableWith (HoldsViaSome @Etale) t_C :=
    isRepresentableWith_fst_of_isTwoCartesian htC_cart htM_et
  have htC_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_C :=
    isRepresentableWith_fst_of_isTwoCartesian htC_cart htM_surj
  obtain ⟨T_C1, q₁, r₁, hq₁_et, hq₁_surj, ⟨α₁⟩⟩ :=
    exists_scheme_pullback_of_etale_surj t_Y.left htY_et htY_surj (t_C.vcomp ambient.toTotal.left)
  have : Etale q₁ := hq₁_et
  have : Surjective q₁ := hq₁_surj
  obtain ⟨T_C2, q₂, r', hq₂_et, hq₂_surj, ⟨α₂⟩⟩ :=
    exists_scheme_pullback_of_etale_surj t_Y'.left htY'_et htY'_surj
      (((schemeStackMap q₁).vcomp t_C).vcomp other.toTotal.left)
  have : Etale q₂ := hq₂_et
  have : Surjective q₂ := hq₂_surj
  let g2 : T_C2 ⟶ T_C := q₂ ≫ q₁
  let r : T_C2 ⟶ T_Y.left := q₂ ≫ r₁
  have hg2_et : Etale g2 := inferInstance
  have hg2_surj : Surjective g2 := inferInstance
  have htC2_et : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap g2).vcomp t_C) :=
    compositionRepresentableEtale (schemeStackMap g2) t_C
      (schemeMap_isRepresentableWith g2 hg2_et) htC_et
  have htC2_surj : IsRepresentableWith (HoldsViaSome @Surjective) ((schemeStackMap g2).vcomp t_C) :=
    compositionRepresentableSurjective (schemeStackMap g2) t_C
      (schemeMap_isRepresentableWith g2 hg2_et)
      (schemeMap_isRepresentableWith g2 hg2_surj) htC_surj
  have hβ₁ : Nonempty (@Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t_Y.left)
      (((schemeStackMap g2).vcomp t_C).vcomp ambient.toTotal.left)) := by
    let q2s : (schemeStack T_C2).toSchPseudofunctor ⟶ (schemeStack T_C1).toSchPseudofunctor :=
      schemeStackMap q₂
    let q1s : (schemeStack T_C1).toSchPseudofunctor ⟶ (schemeStack T_C).toSchPseudofunctor :=
      schemeStackMap q₁
    let r1s : (schemeStack T_C1).toSchPseudofunctor ⟶ (schemeStack T_Y.left).toSchPseudofunctor :=
      schemeStackMap r₁
    let rs : (schemeStack T_C2).toSchPseudofunctor ⟶ (schemeStack T_Y.left).toSchPseudofunctor :=
      schemeStackMap r
    let g2s : (schemeStack T_C2).toSchPseudofunctor ⟶ (schemeStack T_C).toSchPseudofunctor :=
      schemeStackMap g2
    let tCs : (schemeStack T_C).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := t_C
    let tYs : (schemeStack T_Y.left).toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor :=
      t_Y.left
    let toT : C.X.toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor := ambient.toTotal.left
    have hr_eq : rs = q2s ≫ r1s := schemeStackMap_comp_eq q₂ r₁
    have hg2_eq : q2s ≫ q1s = g2s := (schemeStackMap_comp_eq q₂ q₁).symm
    exact ⟨Bicategory.whiskerRightIso (eqToIso hr_eq) tYs ≪≫
      α_ q2s r1s tYs ≪≫ Bicategory.whiskerLeftIso q2s α₁ ≪≫
      (α_ q2s q1s (tCs ≫ toT)).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hg2_eq) (tCs ≫ toT) ≪≫
      (α_ g2s tCs toT).symm⟩
  have hβ₂ : Nonempty (@Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ other.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r').vcomp t_Y'.left)
      (((schemeStackMap g2).vcomp t_C).vcomp other.toTotal.left)) := by
    let q2s : (schemeStack T_C2).toSchPseudofunctor ⟶ (schemeStack T_C1).toSchPseudofunctor :=
      schemeStackMap q₂
    let q1s : (schemeStack T_C1).toSchPseudofunctor ⟶ (schemeStack T_C).toSchPseudofunctor :=
      schemeStackMap q₁
    let g2s : (schemeStack T_C2).toSchPseudofunctor ⟶ (schemeStack T_C).toSchPseudofunctor :=
      schemeStackMap g2
    let tCs : (schemeStack T_C).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := t_C
    let toT' : C.X.toSchPseudofunctor ⟶ other.total.X.toSchPseudofunctor := other.toTotal.left
    have hg2_eq : q2s ≫ q1s = g2s := (schemeStackMap_comp_eq q₂ q₁).symm
    exact ⟨α₂ ≪≫ (α_ q2s (q1s ≫ tCs) toT').symm ≪≫
      Bicategory.whiskerRightIso
        ((α_ q2s q1s tCs).symm ≪≫ Bicategory.whiskerRightIso (eqToIso hg2_eq) tCs)
        toT'⟩
  exact ⟨T_M, t_M, T_C, fam, hpre, t_C, T_C2, g2, hg2_et, hg2_surj, r, r',
    htC_cart, htC2_et, htC2_surj, hβ₁, hβ₂⟩

/-- An affine étale nodal chart of `C` over `Spec R` equipped with a closed base-change presentation
of the nodal substack `Z ⟶ C` whose kernel equals `V.singularLocus R`, together with Cartesian
compatibility squares to fixed étale charts `T_Y` and `T_{Y'}` of the two smoothing ambients. -/
structure AffineNodalComparisonChart
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient other : GWSmoothingAmbient π)
    (e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc))
    (T_Y : Over Ground) (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    (U_Y : Scheme.{0}) (i_Y : U_Y ⟶ T_Y.left)
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X)
    (T_Y' : Over Ground) (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    (U_Y' : Scheme.{0}) (i_Y' : U_Y' ⟶ T_Y'.left)
    (j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X) where
  R : Type
  ringR : CommRing R
  V : Over Ground
  affV : IsAffine V.left
  toSpecR : V.left ⟶ Spec (CommRingCat.of R)
  nodal : AtWorstNodalOfRelativeDimensionOne toSpecR
  t : StackOver.Hom (schemeOverStack V) C
  tEtale : IsRepresentableWith (HoldsViaSome @Etale) t.left
  U : Scheme.{0}
  j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X
  arrow : (map (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left).obj
      (schemePointObject j) ⟶ schemePointObject t.left
  closed : AlgebraicGeometry.IsClosedImmersion (show U ⟶ V.left from arrow.base)
  cartesian : Nonempty (IsTerminal (CostructuredArrow.mk arrow))
  sqZ : IsTwoCartesian j (schemeStackMap (show U ⟶ V.left from arrow.base))
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left t.left
  ker_eq :
    letI : CommRing R := ringR
    letI : V.left.Over (Spec (CommRingCat.of R)) := OverClass.ofHom toSpecR
    letI : SyntomicOfRelativeDimension 1 (V.left ↘ Spec (CommRingCat.of R)) := nodal.syntomic
    letI : Flat (V.left ↘ Spec (CommRingCat.of R)) :=
      SyntomicOfRelativeDimension.flat 1 (V.left ↘ Spec (CommRingCat.of R))
    letI : LocallyOfFinitePresentation (V.left ↘ Spec (CommRingCat.of R)) :=
      SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (V.left ↘ Spec (CommRingCat.of R))
    (show U ⟶ V.left from arrow.base).ker = V.left.singularLocus R
  r : V.left ⟶ T_Y.left
  h : U ⟶ U_Y
  sqY : IsPullback (show U ⟶ V.left from arrow.base) h r i_Y
  compatT : Nonempty (@Iso ((schemeStack V.left).toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t_Y.left) (t.left.vcomp ambient.toTotal.left))
  compatU : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶ ambient.nodes.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap h).vcomp j_Y)
      (j.vcomp (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left))
  r' : V.left ⟶ T_Y'.left
  h' : U ⟶ U_Y'
  sqY' : IsPullback (show U ⟶ V.left from arrow.base) h' r' i_Y'
  compatT' : Nonempty (@Iso ((schemeStack V.left).toSchPseudofunctor ⟶ other.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r').vcomp t_Y'.left) (t.left.vcomp other.toTotal.left))
  compatU' : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶ other.nodes.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap h').vcomp j_Y')
      ((j.vcomp e.left).vcomp (StackOver.twoFibreProductSnd other.toTotal other.inc).left))

attribute [instance] AffineNodalComparisonChart.ringR AffineNodalComparisonChart.affV

/-- The `ClosedBaseChangeChart` of `ι : Z ⟶ C` extracted from an `AffineNodalComparisonChart`. -/
def AffineNodalComparisonChart.B {C M : StackOver Ground} {π : StackOver.Hom C M}
    {ambient other : GWSmoothingAmbient π}
    {e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc)}
    {T_Y : Over Ground} {t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total}
    {U_Y : Scheme.{0}} {i_Y : U_Y ⟶ T_Y.left}
    {j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X}
    {T_Y' : Over Ground} {t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total}
    {U_Y' : Scheme.{0}} {i_Y' : U_Y' ⟶ T_Y'.left}
    {j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X}
    (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y') :
    ClosedBaseChangeChart (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left where
  T := A.V.left
  t := A.t.left
  u := schemePointObject A.j
  arrow := A.arrow
  closed := A.closed
  cartesian := A.cartesian

private def strongTransAssociator {F G H K : SchPseudofunctor.{0}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) :
    (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) := α_ f g h

private def strongTransRightUnitor {F G : SchPseudofunctor.{0}} (f : F ⟶ G) :
    f ≫ 𝟙 G ≅ f := ρ_ f

private def strongTransWhiskerLeft {F G H : SchPseudofunctor.{0}}
    (f : F ⟶ G) {g h : G ⟶ H} (e : g ≅ h) : f ≫ g ≅ f ≫ h :=
  Bicategory.whiskerLeftIso f e

private def strongTransWhiskerRight {F G H : SchPseudofunctor.{0}}
    {f g : F ⟶ G} (e : f ≅ g) (h : G ⟶ H) : f ≫ h ≅ g ≫ h :=
  Bicategory.whiskerRightIso e h

/-- Precomposing a 2-isomorphism `(schemeStackMap r).vcomp a ≅ b.vcomp f` with a scheme morphism
`g : S ⟶ T`. -/
private theorem schemeStackMap_precomp_iso
    {S T U : Scheme.{0}} {X Y : StackInGroupoids.{0}}
    (g : S ⟶ T) (r : T ⟶ U)
    (a : StackInGroupoids.Hom (schemeStack U) Y)
    (b : StackInGroupoids.Hom (schemeStack T) X)
    (f : StackInGroupoids.Hom X Y)
    (c : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap r).vcomp a) (b.vcomp f)) :
    Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (g ≫ r)).vcomp a) (((schemeStackMap g).vcomp b).vcomp f)) :=
  ⟨strongTransWhiskerRight (eqToIso (schemeStackMap_comp_eq g r)) a ≪≫
    strongTransAssociator (schemeStackMap g) (schemeStackMap r) a ≪≫
    strongTransWhiskerLeft (schemeStackMap g) c ≪≫
    (strongTransAssociator (schemeStackMap g) b f).symm⟩

/-- Precomposing a 2-isomorphism `(schemeStackMap r).vcomp a ≅ (b.vcomp e).vcomp f` with a scheme
morphism `g : S ⟶ T`. -/
private theorem schemeStackMap_precomp_iso₂
    {S T U : Scheme.{0}} {X X' Y : StackInGroupoids.{0}}
    (g : S ⟶ T) (r : T ⟶ U)
    (a : StackInGroupoids.Hom (schemeStack U) Y)
    (b : StackInGroupoids.Hom (schemeStack T) X)
    (e : StackInGroupoids.Hom X X')
    (f : StackInGroupoids.Hom X' Y)
    (c : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap r).vcomp a) ((b.vcomp e).vcomp f)) :
    Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (g ≫ r)).vcomp a) ((((schemeStackMap g).vcomp b).vcomp e).vcomp f)) := by
  obtain ⟨c0⟩ := schemeStackMap_precomp_iso g r a (b.vcomp e) f c
  exact ⟨c0 ≪≫ strongTransWhiskerRight (strongTransAssociator (schemeStackMap g) b e).symm f⟩

/-- A terminal arrow `(map ι).obj u ⟶ t` stays terminal after precomposing with a fiberwise
equivalence `e : Z ⟶ Z'` and a 2-isomorphism `he_ι : e ≫ ι' ≅ ι`. -/
theorem terminal_arrow_comp_equiv
    {X Z Z' : StackInGroupoids.{0}}
    (ι : StackInGroupoids.Hom Z X) (ι' : StackInGroupoids.Hom Z' X)
    (e : StackInGroupoids.Hom Z Z') (he_eq : e.IsFiberwiseEquiv)
    (he_ι : @Iso (Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp ι') ι)
    {u : Z.toSchPseudofunctor.CoGrothendieck} {t : X.toSchPseudofunctor.CoGrothendieck}
    (arrow : (map ι).obj u ⟶ t)
    (hcart : Nonempty (IsTerminal (CostructuredArrow.mk arrow))) :
    Nonempty (IsTerminal (CostructuredArrow.mk
      (show (map ι').obj ((map e).obj u) ⟶ t from
        (coGrothendieckMapIso he_ι).hom.app u ≫ arrow))) := by
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (e.app c).toFunctor.IsEquivalence :=
    fun c => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he_eq c.as.unop
  let Ee := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
  let Fe := map e
  let Ge := map Ee.inv
  let hGF : Ge ⋙ Fe ≅ 𝟭 _ :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq Ee.inv Ee.hom).symm ≪≫
      coGrothendieckMapIso Ee.counit ≪≫
      eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq _)
  let hFG : Fe ⋙ Ge ≅ 𝟭 _ :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq Ee.hom Ee.inv).symm ≪≫
      coGrothendieckMapIso Ee.unit.symm ≪≫
      eqToIso (Pseudofunctor.CoGrothendieck.map_id_eq _)
  let eqFe : CategoryTheory.Equivalence _ _ := CategoryTheory.Equivalence.mk Fe Ge hFG.symm hGF
  have : Fe.IsEquivalence := eqFe.isEquivalence_functor
  let η : Fe ⋙ map ι' ≅ map ι :=
    (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq e ι')).symm ≪≫ coGrothendieckMapIso he_ι
  have hη_eq : η.hom.app u = (coGrothendieckMapIso he_ι).hom.app u := by
    have heq : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}
        (he : F = G) (z : C),
        (eqToIso he).hom.app z = eqToHom (congrArg (fun K => K.obj z) he) :=
      fun he z => by subst he; simp
    have hL : (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq e ι').symm).hom.app u = 𝟙 _ := by
      rw [heq]; exact eqToHom_refl _ _
    dsimp only [η]
    change (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq e ι').symm).hom.app u ≫
        (coGrothendieckMapIso he_ι).hom.app u = _
    rw [hL]
    exact Category.id_comp _
  let kη : (map ι').obj (Fe.obj u) ⟶ t := η.hom.app u ≫ arrow
  have hterm_η : Nonempty (IsTerminal (CostructuredArrow.mk kη)) := by
    refine (terminal_arrow_iff kη).2 fun d' γ => ?_
    let d := Fe.objPreimage d'
    let iso_d : Fe.obj d ≅ d' := Fe.objObjPreimageIso d'
    let γ₀ : (map ι).obj d ⟶ t := η.inv.app d ≫ (map ι').map iso_d.hom ≫ γ
    obtain ⟨δ₀, hδ₀, hδ₀_uniq⟩ := (terminal_arrow_iff arrow).1 hcart d γ₀
    let δ : d' ⟶ Fe.obj u := iso_d.inv ≫ Fe.map δ₀
    have hnat : ∀ (f : d ⟶ u),
        (map ι').map (Fe.map f) ≫ η.hom.app u = η.hom.app d ≫ (map ι).map f :=
      fun f => η.hom.naturality f
    refine ⟨δ, ?_, fun δ' hδ' => ?_⟩
    · dsimp only [δ, kη]
      rw [CategoryTheory.Functor.map_comp, Category.assoc,
        ← Category.assoc ((map ι').map (Fe.map δ₀)),
        hnat δ₀, Category.assoc, hδ₀]
      dsimp only [γ₀]
      rw [← Category.assoc (η.hom.app d), η.hom_inv_id_app d, Category.id_comp,
        ← Category.assoc ((map ι').map iso_d.inv), ← CategoryTheory.Functor.map_comp,
        iso_d.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    · obtain ⟨f, hf⟩ := Fe.map_surjective (iso_d.hom ≫ δ')
      have hf_eq : (map ι).map f ≫ arrow = γ₀ := by
        have h1 : η.hom.app d ≫ (map ι).map f ≫ arrow = (map ι').map iso_d.hom ≫ γ := by
          rw [← Category.assoc, ← hnat f, Category.assoc, hf,
            CategoryTheory.Functor.map_comp, Category.assoc]
          exact congrArg ((map ι').map iso_d.hom ≫ ·) hδ'
        dsimp only [γ₀]
        rw [← h1, ← Category.assoc, η.inv_hom_id_app d, Category.id_comp]
      have hf_δ₀ : f = δ₀ := hδ₀_uniq f hf_eq
      rw [hf_δ₀] at hf
      dsimp only [δ]
      rw [hf, ← Category.assoc, iso_d.inv_hom_id, Category.id_comp]
  exact Eq.rec (motive := fun m _ => Nonempty (IsTerminal (CostructuredArrow.mk m)))
    hterm_η (congrArg (· ≫ arrow) hη_eq)

/-- The `ClosedBaseChangeChart` of `ι' : Z' ⟶ C` extracted from an `AffineNodalComparisonChart`,
with the same scheme `A.V.left`, the same immersion `A.B.immersion`, and `u' = (map e.left).obj A.B.u`
definitionally. -/
def AffineNodalComparisonChart.B' {C M : StackOver Ground} {π : StackOver.Hom C M}
    {ambient other : GWSmoothingAmbient π}
    {e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc)}
    (he_eq : e.left.IsFiberwiseEquiv)
    (he_ι : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (StackOver.twoFibreProductFst other.toTotal other.inc).left)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left)
    {T_Y : Over Ground} {t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total}
    {U_Y : Scheme.{0}} {i_Y : U_Y ⟶ T_Y.left}
    {j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X}
    {T_Y' : Over Ground} {t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total}
    {U_Y' : Scheme.{0}} {i_Y' : U_Y' ⟶ T_Y'.left}
    {j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X}
    (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y') :
    ClosedBaseChangeChart (StackOver.twoFibreProductFst other.toTotal other.inc).left :=
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  let ι' := StackOver.twoFibreProductFst other.toTotal other.inc
  let k : (map ι'.left).obj ((map e.left).obj (schemePointObject A.j)) ⟶
      schemePointObject A.t.left :=
    (coGrothendieckMapIso he_ι).hom.app (schemePointObject A.j) ≫ A.arrow
  have hk_base : k.base = A.arrow.base := by
    have h1 : ((coGrothendieckMapIso he_ι).hom.app (schemePointObject A.j)).base = 𝟙 _ :=
      (congrArg (fun m => m.base)
        (coGrothendieckMapIso_hom_app he_ι (schemePointObject A.j))).trans (ι_map_base _ _ _)
    exact (congrArg (· ≫ A.arrow.base) h1).trans (Category.id_comp A.arrow.base)
  let arrow' := arrowWithBase k hk_base
  have hcart_k : Nonempty (IsTerminal (CostructuredArrow.mk k)) :=
    terminal_arrow_comp_equiv ι.left ι'.left e.left he_eq he_ι A.arrow A.cartesian
  have hcart' : Nonempty (IsTerminal (CostructuredArrow.mk arrow')) :=
    Eq.rec (motive := fun m _ => Nonempty (IsTerminal (CostructuredArrow.mk m)))
      hcart_k (arrowWithBase_eq k hk_base).symm
  { T := A.V.left
    t := A.t.left
    u := (map e.left).obj (schemePointObject A.j)
    arrow := arrow'
    closed := A.closed
    cartesian := hcart' }

/-- The arrow of `A.B'` equals `(coGrothendieckMapIso he_ι).hom.app A.B.u ≫ A.B.arrow`. -/
theorem AffineNodalComparisonChart.B'_arrow_eq {C M : StackOver Ground} {π : StackOver.Hom C M}
    {ambient other : GWSmoothingAmbient π}
    {e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc)}
    (he_eq : e.left.IsFiberwiseEquiv)
    (he_ι : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (StackOver.twoFibreProductFst other.toTotal other.inc).left)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left)
    {T_Y : Over Ground} {t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total}
    {U_Y : Scheme.{0}} {i_Y : U_Y ⟶ T_Y.left}
    {j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X}
    {T_Y' : Over Ground} {t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total}
    {U_Y' : Scheme.{0}} {i_Y' : U_Y' ⟶ T_Y'.left}
    {j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X}
    (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y') :
    HEq (A.B' he_eq he_ι).arrow
      ((coGrothendieckMapIso he_ι).hom.app (schemePointObject A.j) ≫ A.arrow) := by
  dsimp only [AffineNodalComparisonChart.B']
  exact heq_of_eq (arrowWithBase_eq _ _)

/-- Refining an `AffineNodalComparisonChart` along any étale morphism `g : W ⟶ A.V.left` from an
affine scheme `W`. -/
theorem AffineNodalComparisonChart.exists_refine
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    {ambient other : GWSmoothingAmbient π}
    {e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc)}
    {T_Y : Over Ground} {t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total}
    {U_Y : Scheme.{0}} {i_Y : U_Y ⟶ T_Y.left}
    {j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X}
    {T_Y' : Over Ground} {t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total}
    {U_Y' : Scheme.{0}} {i_Y' : U_Y' ⟶ T_Y'.left}
    {j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X}
    (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
    {W : Scheme.{0}} [IsAffine W] (g : W ⟶ A.V.left) [Etale g] :
    ∃ (A' : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
      (g_u : schemePointObject A'.j ⟶ schemePointObject A.j),
      A'.V.left = W ∧
      (∀ (hV : A'.V.left = W),
        IsPullback A'.arrow.base g_u.base (eqToHom hV ≫ g) A.arrow.base ∧
        ∃ g_C : schemePointObject A'.t.left ⟶ schemePointObject A.t.left,
          g_C.base = eqToHom hV ≫ g ∧
          (map (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left).map g_u ≫ A.arrow =
            A'.arrow ≫ g_C) := by
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  let V' : Over Ground := Over.mk (g ≫ A.V.hom)
  have hV'_aff : IsAffine V'.left := ‹IsAffine W›
  have ht'_w : ((schemeStackMap g).vcomp A.t.left).vcomp C.toBase =
      (schemeOverStack V').toBase := by
    have h1 := vcomp_assoc_schemeStack (schemeStackMap g) A.t.left C.toBase
    have h2 : (schemeStackMap g).vcomp (A.t.left.vcomp C.toBase) =
        (schemeStackMap g).vcomp (schemeOverStack A.V).toBase :=
      congrArg (fun k => (schemeStackMap g).vcomp k) (Over.w A.t)
    exact h1.symm.trans (h2.trans (schemeStackMap_comp_eq g A.V.hom).symm)
  let t' : StackOver.Hom (schemeOverStack V') C := Over.homMk ((schemeStackMap g).vcomp A.t.left) ht'_w
  have ht'_et : IsRepresentableWith (HoldsViaSome @Etale) t'.left :=
    compositionRepresentableEtale (schemeStackMap g) A.t.left
      (schemeMap_isRepresentableWith g inferInstance) A.tEtale
  let iA : A.U ⟶ A.V.left := A.arrow.base
  let U' : Scheme.{0} := pullback iA g
  let i'₀ : U' ⟶ W := pullback.snd iA g
  let p_U : U' ⟶ A.U := pullback.fst iA g
  have hpb_U : IsPullback p_U i'₀ iA g := IsPullback.of_hasPullback iA g
  have hi'₀_ci : AlgebraicGeometry.IsClosedImmersion i'₀ :=
    MorphismProperty.of_isPullback hpb_U A.closed
  let j' : StackInGroupoids.Hom (schemeStack U')
      (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X :=
    (schemeStackMap p_U).vcomp A.j
  have hsqZ' : IsTwoCartesian j' (schemeStackMap i'₀) ι.left t'.left :=
    isTwoCartesian_paste_left A.sqZ (schemePullbackIsTwoCartesian hpb_U) rfl rfl
  let g_C : schemePointObject t'.left ⟶ schemePointObject A.t.left := evalArrow A.t.left g
  have hg_C_base : g_C.base = g := evalArrow_base A.t.left g
  obtain ⟨arr'₀, harr'₀_base, hcart'₀⟩ := hsqZ'.exists_terminal_arrow
  let arr' := arrowWithBase arr'₀ harr'₀_base
  have hcart' : Nonempty (IsTerminal (CostructuredArrow.mk arr')) :=
    Eq.rec (motive := fun m _ => Nonempty (IsTerminal (CostructuredArrow.mk m)))
      hcart'₀ (arrowWithBase_eq arr'₀ harr'₀_base).symm
  have hnodal' : AtWorstNodalOfRelativeDimensionOne (g ≫ A.toSpecR) :=
    A.nodal.comp_of_etale g
  have hker' : letI : W.Over (Spec (CommRingCat.of A.R)) := OverClass.ofHom (g ≫ A.toSpecR)
      letI : SyntomicOfRelativeDimension 1 (W ↘ Spec (CommRingCat.of A.R)) := hnodal'.syntomic
      letI : Flat (W ↘ Spec (CommRingCat.of A.R)) :=
        SyntomicOfRelativeDimension.flat 1 (W ↘ Spec (CommRingCat.of A.R))
      letI : LocallyOfFinitePresentation (W ↘ Spec (CommRingCat.of A.R)) :=
        SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (W ↘ Spec (CommRingCat.of A.R))
      i'₀.ker = W.singularLocus A.R := by
    let : A.V.left.Over (Spec (CommRingCat.of A.R)) := OverClass.ofHom A.toSpecR
    let : W.Over (Spec (CommRingCat.of A.R)) := OverClass.ofHom (g ≫ A.toSpecR)
    have : g.IsOver (Spec (CommRingCat.of A.R)) := ⟨rfl⟩
    have : AlgebraicGeometry.IsClosedImmersion iA := A.closed
    have : SyntomicOfRelativeDimension 1 (A.V.left ↘ Spec (CommRingCat.of A.R)) := A.nodal.syntomic
    have : SyntomicOfRelativeDimension 1 (W ↘ Spec (CommRingCat.of A.R)) := hnodal'.syntomic
    have : Flat (A.V.left ↘ Spec (CommRingCat.of A.R)) :=
      SyntomicOfRelativeDimension.flat 1 (A.V.left ↘ Spec (CommRingCat.of A.R))
    have : LocallyOfFinitePresentation (A.V.left ↘ Spec (CommRingCat.of A.R)) :=
      SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (A.V.left ↘ Spec (CommRingCat.of A.R))
    have : Flat (W ↘ Spec (CommRingCat.of A.R)) :=
      SyntomicOfRelativeDimension.flat 1 (W ↘ Spec (CommRingCat.of A.R))
    have : LocallyOfFinitePresentation (W ↘ Spec (CommRingCat.of A.R)) :=
      SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (W ↘ Spec (CommRingCat.of A.R))
    have h1 : i'₀.ker = iA.ker.comap g :=
      Scheme.IdealSheafData.ker_eq_comap_of_isPullback iA hpb_U.flip
    have h2 : iA.ker = A.V.left.singularLocus A.R := A.ker_eq
    have h3 : W.singularLocus A.R = (A.V.left.singularLocus A.R).comap g :=
      Scheme.singularLocus_eq_comap_of_etale (X := A.V.left) (X' := W) (R := A.R) g
    exact h1.trans ((congrArg (fun I => I.comap g) h2).trans h3.symm)
  have hsqY' : IsPullback i'₀ (p_U ≫ A.h) (g ≫ A.r) i_Y := hpb_U.flip.paste_vert A.sqY
  have hsqY'' : IsPullback i'₀ (p_U ≫ A.h') (g ≫ A.r') i_Y' := hpb_U.flip.paste_vert A.sqY'
  have hcT_new : Nonempty (@Iso ((schemeStack V'.left).toSchPseudofunctor ⟶
      ambient.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (g ≫ A.r)).vcomp t_Y.left) (t'.left.vcomp ambient.toTotal.left)) :=
    schemeStackMap_precomp_iso g A.r t_Y.left A.t.left ambient.toTotal.left A.compatT.some
  have hcU_new : Nonempty (@Iso ((schemeStack U').toSchPseudofunctor ⟶
      ambient.nodes.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (p_U ≫ A.h)).vcomp j_Y)
      (j'.vcomp (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left)) :=
    schemeStackMap_precomp_iso p_U A.h j_Y A.j
      (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left A.compatU.some
  have hcT'_new : Nonempty (@Iso ((schemeStack V'.left).toSchPseudofunctor ⟶
      other.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (g ≫ A.r')).vcomp t_Y'.left) (t'.left.vcomp other.toTotal.left)) :=
    schemeStackMap_precomp_iso g A.r' t_Y'.left A.t.left other.toTotal.left A.compatT'.some
  have hcU'_new : Nonempty (@Iso ((schemeStack U').toSchPseudofunctor ⟶
      other.nodes.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (p_U ≫ A.h')).vcomp j_Y')
      ((j'.vcomp e.left).vcomp (StackOver.twoFibreProductSnd other.toTotal other.inc).left)) :=
    schemeStackMap_precomp_iso₂ p_U A.h' j_Y' A.j e.left
      (StackOver.twoFibreProductSnd other.toTotal other.inc).left A.compatU'.some
  obtain ⟨g_u, hg_u, -⟩ := (terminal_arrow_iff A.arrow).1 A.cartesian
    (schemePointObject j') (arr' ≫ g_C)
  have hg_u_base : g_u.base = p_U := by
    have hb : g_u.base ≫ iA = i'₀ ≫ g :=
      (congrArg (fun m => m.base) hg_u).trans (congrArg (i'₀ ≫ ·) hg_C_base)
    have : AlgebraicGeometry.IsClosedImmersion iA := A.closed
    exact (cancel_mono iA).1 (hb.trans hpb_U.w.symm)
  have hpb_g : IsPullback i'₀ g_u.base g iA := by
    rw [hg_u_base]; exact hpb_U.flip
  let A' : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y' :=
    { R := A.R
      ringR := A.ringR
      V := V'
      affV := hV'_aff
      toSpecR := g ≫ A.toSpecR
      nodal := hnodal'
      t := t'
      tEtale := ht'_et
      U := U'
      j := j'
      arrow := arr'
      closed := hi'₀_ci
      cartesian := hcart'
      sqZ := hsqZ'
      ker_eq := hker'
      r := g ≫ A.r
      h := p_U ≫ A.h
      sqY := hsqY'
      compatT := hcT_new
      compatU := hcU_new
      r' := g ≫ A.r'
      h' := p_U ≫ A.h'
      sqY' := hsqY''
      compatT' := hcT'_new
      compatU' := hcU'_new }
  refine ⟨A', g_u, rfl, fun hV => ?_⟩
  have hEq : eqToHom hV ≫ g = g := Category.id_comp g
  refine ⟨Eq.rec (motive := fun m _ => IsPullback i'₀ g_u.base m iA) hpb_g hEq.symm,
    g_C, hg_C_base.trans hEq.symm, hg_u⟩

/-- Pulling back the closed nodal locus along an étale map into a prestable family chart yields the
singular locus ideal sheaf over `Spec Γ(U_M, ⊤)`. -/
private theorem ker_eq_singularLocus_of_etale_nodalChart
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π)
    {T_M T_C : Scheme.{0}} (t_M : StackInGroupoids.Hom (schemeStack T_M) M.X)
    (fam : T_C ⟶ T_M) [PrestableFamily fam]
    (t_C : StackInGroupoids.Hom (schemeStack T_C) C.X)
    (htC_cart : IsTwoCartesian t_C (schemeStackMap fam) π.left t_M)
    (U_M : T_M.Opens) [IsAffine U_M.toScheme]
    {V : Scheme.{0}} (toPreC : V ⟶ (fam ⁻¹ᵁ U_M).toScheme) [Etale toPreC]
    (toPreC_top : V ⟶ ((fam ∣_ U_M) ⁻¹ᵁ ⊤).toScheme) [Etale toPreC_top]
    (htoPreC_top : toPreC_top ≫ ((fam ∣_ U_M) ⁻¹ᵁ ⊤).ι = toPreC)
    (hnodal_top : AtWorstNodalOfRelativeDimensionOne
      (((fam ∣_ U_M) ∣_ ⊤) ≫ (isAffineOpen_top U_M.toScheme).isoSpec.hom))
    (hnodal_V : AtWorstNodalOfRelativeDimensionOne
      (toPreC_top ≫ ((fam ∣_ U_M) ∣_ ⊤) ≫ (isAffineOpen_top U_M.toScheme).isoSpec.hom))
    {U_V : Scheme.{0}} (i_V : U_V ⟶ V) [AlgebraicGeometry.IsClosedImmersion i_V]
    (j_V : StackInGroupoids.Hom (schemeStack U_V)
      (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X)
    (t_V_left : StackInGroupoids.Hom (schemeStack V) C.X)
    (ht_iso : @Iso ((schemeStack V).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap toPreC).vcomp ((schemeStackMap (fam ⁻¹ᵁ U_M).ι).vcomp t_C)) t_V_left)
    (hsqZ_V : IsTwoCartesian j_V (schemeStackMap i_V)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left t_V_left) :
    let R : Type := Γ(U_M.toScheme, (⊤ : U_M.toScheme.Opens))
    let toSpecR : V ⟶ Spec (CommRingCat.of R) :=
      toPreC_top ≫ ((fam ∣_ U_M) ∣_ ⊤) ≫ (isAffineOpen_top U_M.toScheme).isoSpec.hom
    letI : V.Over (Spec (CommRingCat.of R)) := OverClass.ofHom toSpecR
    letI : SyntomicOfRelativeDimension 1 (V ↘ Spec (CommRingCat.of R)) := hnodal_V.syntomic
    letI : Flat (V ↘ Spec (CommRingCat.of R)) :=
      SyntomicOfRelativeDimension.flat 1 (V ↘ Spec (CommRingCat.of R))
    letI : LocallyOfFinitePresentation (V ↘ Spec (CommRingCat.of R)) :=
      SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 (V ↘ Spec (CommRingCat.of R))
    i_V.ker = V.singularLocus R := by
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  let Vtop : U_M.toScheme.affineOpens := ⟨⊤, isAffineOpen_top U_M.toScheme⟩
  let R : Type := Γ(U_M.toScheme, (⊤ : U_M.toScheme.Opens))
  let fam_UM : (fam ⁻¹ᵁ U_M).toScheme ⟶ U_M.toScheme := fam ∣_ U_M
  let fam_top : (fam_UM ⁻¹ᵁ ⊤).toScheme ⟶ Spec (CommRingCat.of R) :=
    (fam_UM ∣_ ⊤) ≫ Vtop.property.isoSpec.hom
  let toSpecR : V ⟶ Spec (CommRingCat.of R) := toPreC_top ≫ fam_top
  have hpb_UM : IsPullback (fam ⁻¹ᵁ U_M).ι fam_UM fam U_M.ι :=
    (isPullback_morphismRestrict fam U_M).flip
  have hpre_UM : PrestableFamily fam_UM := PrestableFamily.of_isPullback hpb_UM
  have hsq_preUM : IsTwoCartesian ((schemeStackMap (fam ⁻¹ᵁ U_M).ι).vcomp t_C)
      (schemeStackMap fam_UM) π.left ((schemeStackMap U_M.ι).vcomp t_M) :=
    isTwoCartesian_paste_left htC_cart (schemePullbackIsTwoCartesian hpb_UM) rfl rfl
  obtain ⟨sqUM, hapexUM, hfstUM, hsndUM⟩ := hsq_preUM
  let N_UM : NodalSchemeChart π.left :=
    { base := U_M.toScheme
      baseCompact := inferInstance
      baseQuasiSeparated := inferInstance
      curve := (fam ⁻¹ᵁ U_M).toScheme
      toBase := (schemeStackMap U_M.ι).vcomp t_M
      toCurve := (schemeStackMap (fam ⁻¹ᵁ U_M).ι).vcomp t_C
      family := fam_UM
      prestable := hpre_UM
      cartesian := TwoCartesianSquareAt.mk sqUM hapexUM hfstUM hsndUM }
  have hIncCI : IsClosedImmersion ambient.inc.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff 2 ambient.inc.left).mp ambient.regular).1
  have hιCI : IsClosedImmersion ι.left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian ambient.toTotal.left ambient.inc.left)
      hIncCI
  obtain ⟨R_UM, hR_UM⟩ := hιCI.2.2 N_UM.curve N_UM.toCurve
  let U_UM : Scheme.{0} := hR_UM.1.pullback (𝟙 (yoneda.obj N_UM.curve))
  let i_UM : U_UM ⟶ N_UM.curve := hR_UM.1.snd (𝟙 (yoneda.obj N_UM.curve))
  let ePb_UM := hR_UM.1.isPullback (𝟙 (yoneda.obj N_UM.curve))
  have : AlgebraicGeometry.IsClosedImmersion i_UM := hR_UM.2 _ _ _ ePb_UM
  let eIso_UM : yoneda.obj U_UM ≅ R_UM.space :=
    { hom := hR_UM.1.fst (𝟙 (yoneda.obj N_UM.curve))
      inv := ePb_UM.lift (𝟙 R_UM.space) R_UM.toBase (by simp)
      hom_inv_id := ePb_UM.hom_ext
        (by rw [Category.assoc, ePb_UM.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, ePb_UM.lift_snd, ePb_UM.w, Category.comp_id, Category.id_comp])
      inv_hom_id := ePb_UM.lift_fst _ _ _ }
  have hiUM_eq : yoneda.preimage (eIso_UM.hom ≫ R_UM.toBase) = i_UM := by
    have hw : eIso_UM.hom ≫ R_UM.toBase = yoneda.map i_UM := by
      have h := ePb_UM.w; rw [Category.comp_id] at h; exact h
    rw [hw, CategoryTheory.Functor.preimage_map]
  have hcart_UM₀ := spaceRep_isTwoCartesian ι.left N_UM.toCurve R_UM eIso_UM
  dsimp only at hcart_UM₀
  rw [hiUM_eq] at hcart_UM₀
  obtain ⟨toZ_UM, hcart_UM⟩ :
      ∃ toZ : StackInGroupoids.Hom (schemeStack U_UM)
          (StackOver.twoFibreProduct ambient.toTotal ambient.inc).X,
        IsTwoCartesian toZ (schemeStackMap i_UM) ι.left N_UM.toCurve :=
    ⟨_, hcart_UM₀⟩
  have hker_top := gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus
    ambient N_UM i_UM toZ_UM hcart_UM Vtop
  let U_pb : Scheme.{0} := pullback i_UM toPreC
  let i_pb : U_pb ⟶ V := pullback.snd i_UM toPreC
  let p_pb : U_pb ⟶ U_UM := pullback.fst i_UM toPreC
  have hpb_toPreC : IsPullback p_pb i_pb i_UM toPreC := IsPullback.of_hasPullback i_UM toPreC
  have : AlgebraicGeometry.IsClosedImmersion i_pb := inferInstance
  have hcart_pb : IsTwoCartesian ((schemeStackMap p_pb).vcomp toZ_UM) (schemeStackMap i_pb)
      ι.left t_V_left :=
    isTwoCartesian_of_iso_bottom ht_iso
      (isTwoCartesian_paste_left hcart_UM (schemePullbackIsTwoCartesian hpb_toPreC) rfl rfl)
  obtain ⟨e_ker, he_ker, -⟩ := schemeIso_of_twoCart_same_bottom hsqZ_V hcart_pb
  have hker_eq_pb : i_V.ker = i_pb.ker := by
    rw [← he_ker, Scheme.Hom.ker_comp_of_isIso]
  have hker_pb : i_pb.ker = i_UM.ker.comap toPreC :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_UM hpb_toPreC.flip
  have hpb_top : IsPullback (i_UM ∣_ (fam_UM ⁻¹ᵁ ⊤))
      ((i_UM ⁻¹ᵁ (fam_UM ⁻¹ᵁ ⊤)).ι) (fam_UM ⁻¹ᵁ ⊤).ι i_UM :=
    isPullback_morphismRestrict i_UM (fam_UM ⁻¹ᵁ ⊤)
  have hker_top_comap : (i_UM ∣_ (fam_UM ⁻¹ᵁ ⊤)).ker = i_UM.ker.comap (fam_UM ⁻¹ᵁ ⊤).ι :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i_UM hpb_top
  have hker_pb2 : i_UM.ker.comap toPreC = (i_UM ∣_ (fam_UM ⁻¹ᵁ ⊤)).ker.comap toPreC_top := by
    rw [hker_top_comap, ← Scheme.IdealSheafData.comap_comp, htoPreC_top]
  let : (fam_UM ⁻¹ᵁ ⊤).toScheme.Over (Spec (CommRingCat.of R)) := OverClass.ofHom fam_top
  let : V.Over (Spec (CommRingCat.of R)) := OverClass.ofHom toSpecR
  have : toPreC_top.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
  have : SyntomicOfRelativeDimension 1 ((fam_UM ⁻¹ᵁ ⊤).toScheme ↘ Spec (CommRingCat.of R)) :=
    hnodal_top.syntomic
  have : SyntomicOfRelativeDimension 1 (V ↘ Spec (CommRingCat.of R)) := hnodal_V.syntomic
  have : Flat ((fam_UM ⁻¹ᵁ ⊤).toScheme ↘ Spec (CommRingCat.of R)) :=
    SyntomicOfRelativeDimension.flat 1 _
  have : LocallyOfFinitePresentation ((fam_UM ⁻¹ᵁ ⊤).toScheme ↘ Spec (CommRingCat.of R)) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 _
  have : Flat (V ↘ Spec (CommRingCat.of R)) := SyntomicOfRelativeDimension.flat 1 _
  have : LocallyOfFinitePresentation (V ↘ Spec (CommRingCat.of R)) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 _
  have hsing_et : V.singularLocus R =
      ((fam_UM ⁻¹ᵁ ⊤).toScheme.singularLocus R).comap toPreC_top :=
    Scheme.singularLocus_eq_comap_of_etale toPreC_top
  exact hker_eq_pb.trans (hker_pb.trans (hker_pb2.trans
    ((congrArg (fun I => I.comap toPreC_top) hker_top).trans hsing_et.symm)))

/-- Building an `AffineNodalComparisonChart` on an affine open `V_open` of the common étale
atlas `T_C2` lying over an affine open `U_M` of `T_M`. -/
private theorem exists_chart_on_affineOpen
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient other : GWSmoothingAmbient π)
    (e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc))
    (he_eq : e.left.IsFiberwiseEquiv)
    (he_ι : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (StackOver.twoFibreProductFst other.toTotal other.inc).left)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left)
    {T_Y : Over Ground} (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    {U_Y : Scheme.{0}} (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X)
    (hsqY : IsTwoCartesian j_Y (schemeStackMap i_Y) ambient.inc.left t_Y.left)
    {T_Y' : Over Ground} (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    {U_Y' : Scheme.{0}} (i_Y' : U_Y' ⟶ T_Y'.left) [AlgebraicGeometry.IsClosedImmersion i_Y']
    (j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X)
    (hsqY' : IsTwoCartesian j_Y' (schemeStackMap i_Y') other.inc.left t_Y'.left)
    {T_M T_C T_C2 : Scheme.{0}}
    (t_M : StackInGroupoids.Hom (schemeStack T_M) M.X)
    (fam : T_C ⟶ T_M) [PrestableFamily fam]
    (t_C : StackInGroupoids.Hom (schemeStack T_C) C.X)
    (htC_cart : IsTwoCartesian t_C (schemeStackMap fam) π.left t_M)
    (g2 : T_C2 ⟶ T_C) [Etale g2]
    (r : T_C2 ⟶ T_Y.left) (r' : T_C2 ⟶ T_Y'.left)
    (htC2_et : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap g2).vcomp t_C))
    (β₁ : @Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ ambient.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t_Y.left) (((schemeStackMap g2).vcomp t_C).vcomp ambient.toTotal.left))
    (β₂ : @Iso ((schemeStack T_C2).toSchPseudofunctor ⟶ other.total.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r').vcomp t_Y'.left) (((schemeStackMap g2).vcomp t_C).vcomp other.toTotal.left))
    (U_M : T_M.Opens) [IsAffine U_M.toScheme]
    (V_open : T_C2.Opens) [IsAffine V_open.toScheme]
    (hV_sub : (V_open : Set T_C2) ⊆ ((g2 ≫ fam) ⁻¹ᵁ U_M : Set T_C2)) :
    ∃ (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
      (hV : A.V.left = V_open.toScheme)
      (e_V : schemePointObject A.B.t ⟶ schemePointObject ((schemeStackMap g2).vcomp t_C)),
      e_V.base = eqToHom hV ≫ V_open.ι := by
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  let ι' := StackOver.twoFibreProductFst other.toTotal other.inc
  let tC2 : StackInGroupoids.Hom (schemeStack T_C2) C.X := (schemeStackMap g2).vcomp t_C
  let Vtop : U_M.toScheme.affineOpens := ⟨⊤, isAffineOpen_top U_M.toScheme⟩
  let R : Type := Γ(U_M.toScheme, (⊤ : U_M.toScheme.Opens))
  let fam_UM : (fam ⁻¹ᵁ U_M).toScheme ⟶ U_M.toScheme := fam ∣_ U_M
  have hpb_UM : IsPullback (fam ⁻¹ᵁ U_M).ι fam_UM fam U_M.ι :=
    (isPullback_morphismRestrict fam U_M).flip
  have hpre_UM : PrestableFamily fam_UM := PrestableFamily.of_isPullback hpb_UM
  have hVg2_le : Set.range (V_open.ι ≫ g2) ⊆ Set.range (fam ⁻¹ᵁ U_M).ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨g2 y.1, hV_sub y.2⟩, rfl⟩
  let toPreC : V_open.toScheme ⟶ (fam ⁻¹ᵁ U_M).toScheme :=
    IsOpenImmersion.lift (fam ⁻¹ᵁ U_M).ι (V_open.ι ≫ g2) hVg2_le
  have htoPreC : toPreC ≫ (fam ⁻¹ᵁ U_M).ι = V_open.ι ≫ g2 :=
    IsOpenImmersion.lift_fac (fam ⁻¹ᵁ U_M).ι (V_open.ι ≫ g2) hVg2_le
  have htoPreC_et : Etale toPreC := by
    have : Etale (toPreC ≫ (fam ⁻¹ᵁ U_M).ι) := by rw [htoPreC]; infer_instance
    exact AlgebraicGeometry.Etale.of_comp toPreC (fam ⁻¹ᵁ U_M).ι
  have hV_top_sub : Set.range toPreC ⊆ Set.range (fam_UM ⁻¹ᵁ ⊤).ι := fun _ _ => ⟨⟨_, trivial⟩, rfl⟩
  let toPreC_top : V_open.toScheme ⟶ (fam_UM ⁻¹ᵁ ⊤).toScheme :=
    IsOpenImmersion.lift (fam_UM ⁻¹ᵁ ⊤).ι toPreC hV_top_sub
  have htoPreC_top : toPreC_top ≫ (fam_UM ⁻¹ᵁ ⊤).ι = toPreC :=
    IsOpenImmersion.lift_fac (fam_UM ⁻¹ᵁ ⊤).ι toPreC hV_top_sub
  have : Etale toPreC := htoPreC_et
  have htoPreC_top_et : Etale toPreC_top := by
    have : Etale (toPreC_top ≫ (fam_UM ⁻¹ᵁ ⊤).ι) := by rw [htoPreC_top]; infer_instance
    exact AlgebraicGeometry.Etale.of_comp toPreC_top (fam_UM ⁻¹ᵁ ⊤).ι
  let fam_top : (fam_UM ⁻¹ᵁ ⊤).toScheme ⟶ Spec (CommRingCat.of R) :=
    (fam_UM ∣_ ⊤) ≫ Vtop.property.isoSpec.hom
  let toSpecR : V_open.toScheme ⟶ Spec (CommRingCat.of R) := toPreC_top ≫ fam_top
  have hpre_top : PrestableFamily (fam_UM ∣_ ⊤) :=
    PrestableFamily.of_isPullback (isPullback_morphismRestrict fam_UM ⊤).flip
  have hnodal_top : AtWorstNodalOfRelativeDimensionOne fam_top :=
    (AtWorstNodalOfRelativeDimensionOne.cancel_right_of_respectsIso (fam_UM ∣_ ⊤)
      Vtop.property.isoSpec.hom).2 hpre_top.atWorstNodalOfRelativeDimensionOne
  have hnodal_V : AtWorstNodalOfRelativeDimensionOne toSpecR :=
    hnodal_top.comp_of_etale toPreC_top
  let t_V_left : StackInGroupoids.Hom (schemeStack V_open.toScheme) C.X :=
    (schemeStackMap V_open.ι).vcomp tC2
  let toGround : V_open.toScheme ⟶ Ground :=
    ((t_V_left.vcomp C.toBase).app ⟨op V_open.toScheme⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ |>.down.as
  let V_over : Over Ground := Over.mk toGround
  have htV_w : t_V_left.vcomp C.toBase = (schemeOverStack V_over).toBase := by
    apply strongTrans_eq_of_pt; intro S f
    cases f with | up f => cases f with | mk f =>
    have hnat := (Cat.Hom.toNatIso ((t_V_left.vcomp C.toBase).naturality f.op.toLoc)).hom.app ⟨⟨𝟙 _⟩⟩
    have h1 := Discrete.eq_of_hom hnat
    change (((t_V_left.vcomp C.toBase).app ⟨op S⟩).toFunctor.obj ⟨⟨f ≫ 𝟙 _⟩⟩).down.as =
      f ≫ toGround at h1
    rw [Category.comp_id] at h1
    exact h1
  let t_V : StackOver.Hom (schemeOverStack V_over) C := Over.homMk t_V_left htV_w
  have htV_et : IsRepresentableWith (HoldsViaSome @Etale) t_V.left :=
    compositionRepresentableEtale (schemeStackMap V_open.ι) tC2
      (schemeMap_isRepresentableWith V_open.ι inferInstance) htC2_et
  let r_V : V_open.toScheme ⟶ T_Y.left := V_open.ι ≫ r
  let U_V : Scheme.{0} := pullback i_Y r_V
  let i_V₀ : U_V ⟶ V_open.toScheme := pullback.snd i_Y r_V
  let h_V : U_V ⟶ U_Y := pullback.fst i_Y r_V
  have hpb_Y : IsPullback h_V i_V₀ i_Y r_V := IsPullback.of_hasPullback i_Y r_V
  have hiV₀_ci : AlgebraicGeometry.IsClosedImmersion i_V₀ := inferInstance
  have hcT_V : Nonempty (@Iso ((schemeStack V_open.toScheme).toSchPseudofunctor ⟶
      ambient.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r_V).vcomp t_Y.left) (t_V.left.vcomp ambient.toTotal.left)) :=
    schemeStackMap_precomp_iso V_open.ι r t_Y.left tC2 ambient.toTotal.left β₁
  have houter_Z : IsTwoCartesian ((schemeStackMap h_V).vcomp j_Y) (schemeStackMap i_V₀)
      ambient.inc.left (t_V.left.vcomp ambient.toTotal.left) :=
    isTwoCartesian_of_iso_bottom hcT_V.some
      (isTwoCartesian_paste_left hsqY (schemePullbackIsTwoCartesian hpb_Y) rfl rfl)
  have hZ_cart : IsTwoCartesian (StackOver.twoFibreProductSnd ambient.toTotal ambient.inc).left
      ι.left ambient.inc.left ambient.toTotal.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      ambient.toTotal.left ambient.inc.left)
  obtain ⟨j_V, hsqZ_V, ⟨cU_V_inv⟩⟩ := exists_lift_twoCart_cancel hZ_cart houter_Z
  let r'_V : V_open.toScheme ⟶ T_Y'.left := V_open.ι ≫ r'
  let U'_V : Scheme.{0} := pullback i_Y' r'_V
  let i'_V₀ : U'_V ⟶ V_open.toScheme := pullback.snd i_Y' r'_V
  let h'_V₀ : U'_V ⟶ U_Y' := pullback.fst i_Y' r'_V
  have hpb_Y'₀ : IsPullback h'_V₀ i'_V₀ i_Y' r'_V := IsPullback.of_hasPullback i_Y' r'_V
  have hcT'_V : Nonempty (@Iso ((schemeStack V_open.toScheme).toSchPseudofunctor ⟶
      other.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r'_V).vcomp t_Y'.left) (t_V.left.vcomp other.toTotal.left)) :=
    schemeStackMap_precomp_iso V_open.ι r' t_Y'.left tC2 other.toTotal.left β₂
  have houter_Z' : IsTwoCartesian ((schemeStackMap h'_V₀).vcomp j_Y') (schemeStackMap i'_V₀)
      other.inc.left (t_V.left.vcomp other.toTotal.left) :=
    isTwoCartesian_of_iso_bottom hcT'_V.some
      (isTwoCartesian_paste_left hsqY' (schemePullbackIsTwoCartesian hpb_Y'₀) rfl rfl)
  have hZ'_cart : IsTwoCartesian (StackOver.twoFibreProductSnd other.toTotal other.inc).left
      ι'.left other.inc.left other.toTotal.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      other.toTotal.left other.inc.left)
  obtain ⟨j'_V, hsqZ'_V, ⟨cU'_V_inv⟩⟩ := exists_lift_twoCart_cancel hZ'_cart houter_Z'
  have hsqZ_via_e : IsTwoCartesian (j_V.vcomp e.left) (schemeStackMap i_V₀) ι'.left t_V.left := by
    have hcell : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp ι'.left) (ι.left.vcomp (𝟙 C.X.toSchPseudofunctor)) :=
      he_ι ≪≫ (strongTransRightUnitor ι.left).symm
    have he_cart : IsTwoCartesian e.left ι.left ι'.left (𝟙 C.X.toSchPseudofunctor) :=
      isTwoCartesian_of_isFiberwiseEquiv he_eq (StackInGroupoids.Hom.isFiberwiseEquiv_id C.X)
        hcell.hom.as fun U =>
          ⟨hcell.inv.as.app U,
            congrArg (fun k => k.as.app U) hcell.hom_inv_id,
            congrArg (fun k => k.as.app U) hcell.inv_hom_id⟩
    exact isTwoCartesian_of_iso_bottom (strongTransRightUnitor t_V.left)
      (isTwoCartesian_paste_left he_cart hsqZ_V rfl rfl)
  obtain ⟨eU, heU_eq, ⟨heU_top⟩⟩ := schemeIso_of_twoCart_same_bottom hsqZ_via_e hsqZ'_V
  let h'_V : U_V ⟶ U_Y' := eU.hom ≫ h'_V₀
  have hpb_Y' : IsPullback i_V₀ h'_V r'_V i_Y' :=
    IsPullback.of_iso hpb_Y'₀.flip eU.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, ← heU_eq, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.comp_id])
      (by simp [h'_V]) (by simp) (by simp)
  have hcU'_V : Nonempty (@Iso ((schemeStack U_V).toSchPseudofunctor ⟶
      other.nodes.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap h'_V).vcomp j_Y')
      ((j_V.vcomp e.left).vcomp (StackOver.twoFibreProductSnd other.toTotal other.inc).left)) := by
    obtain ⟨c0⟩ := schemeStackMap_precomp_iso eU.hom h'_V₀ j_Y' j'_V
      (StackOver.twoFibreProductSnd other.toTotal other.inc).left cU'_V_inv.symm
    exact ⟨c0 ≪≫ strongTransWhiskerRight heU_top
      (StackOver.twoFibreProductSnd other.toTotal other.inc).left⟩
  have ht_iso : @Iso ((schemeStack V_open.toScheme).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap toPreC).vcomp ((schemeStackMap (fam ⁻¹ᵁ U_M).ι).vcomp t_C)) t_V_left := by
    have h12 : (schemeStackMap toPreC).vcomp (schemeStackMap (fam ⁻¹ᵁ U_M).ι) =
        (schemeStackMap V_open.ι).vcomp (schemeStackMap g2) :=
      (schemeStackMap_comp_eq toPreC (fam ⁻¹ᵁ U_M).ι).symm.trans
        ((congrArg schemeStackMap htoPreC).trans (schemeStackMap_comp_eq V_open.ι g2))
    let e12 : @Iso ((schemeStack V_open.toScheme).toSchPseudofunctor ⟶
        (schemeStack T_C).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap toPreC).vcomp (schemeStackMap (fam ⁻¹ᵁ U_M).ι))
        ((schemeStackMap V_open.ι).vcomp (schemeStackMap g2)) := eqToIso h12
    exact (strongTransAssociator (schemeStackMap toPreC) (schemeStackMap (fam ⁻¹ᵁ U_M).ι) t_C).symm ≪≫
      strongTransWhiskerRight e12 t_C ≪≫
      strongTransAssociator (schemeStackMap V_open.ι) (schemeStackMap g2) t_C
  have hker_V := ker_eq_singularLocus_of_etale_nodalChart ambient t_M fam t_C htC_cart U_M
    toPreC toPreC_top htoPreC_top hnodal_top hnodal_V i_V₀ j_V t_V_left ht_iso hsqZ_V
  obtain ⟨arr₀, harr₀_base, hcart₀⟩ := hsqZ_V.exists_terminal_arrow
  let arr := arrowWithBase arr₀ harr₀_base
  have hcart : Nonempty (IsTerminal (CostructuredArrow.mk arr)) :=
    Eq.rec (motive := fun m _ => Nonempty (IsTerminal (CostructuredArrow.mk m)))
      hcart₀ (arrowWithBase_eq arr₀ harr₀_base).symm
  let A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y' :=
    { R := R
      ringR := inferInstance
      V := V_over
      affV := ‹IsAffine V_open.toScheme›
      toSpecR := toSpecR
      nodal := hnodal_V
      t := t_V
      tEtale := htV_et
      U := U_V
      j := j_V
      arrow := arr
      closed := hiV₀_ci
      cartesian := hcart
      sqZ := hsqZ_V
      ker_eq := hker_V
      r := r_V
      h := h_V
      sqY := hpb_Y.flip
      compatT := hcT_V
      compatU := ⟨cU_V_inv.symm⟩
      r' := r'_V
      h' := h'_V
      sqY' := hpb_Y'
      compatT' := hcT'_V
      compatU' := hcU'_V }
  exact ⟨A, rfl, evalArrow tC2 V_open.ι, (evalArrow_base tC2 V_open.ι).trans (Category.id_comp _).symm⟩

/-- Every point `p` of every test point `x` of `C` has an étale neighborhood mapping into some
`AffineNodalComparisonChart`. -/
theorem exists_affineNodalComparisonChart_pointwise_cover
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (hM : IsSeparatedDMFiniteType M)
    (ambient other : GWSmoothingAmbient π)
    (e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc))
    (he_eq : e.left.IsFiberwiseEquiv)
    (he_ι : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (StackOver.twoFibreProductFst other.toTotal other.inc).left)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left)
    {T_Y : Over Ground} (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    (htY_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    (htY_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y.left)
    {U_Y : Scheme.{0}} (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X)
    (hsqY : IsTwoCartesian j_Y (schemeStackMap i_Y) ambient.inc.left t_Y.left)
    {T_Y' : Over Ground} (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    (htY'_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y'.left)
    (htY'_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y'.left)
    {U_Y' : Scheme.{0}} (i_Y' : U_Y' ⟶ T_Y'.left) [AlgebraicGeometry.IsClosedImmersion i_Y']
    (j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X)
    (hsqY' : IsTwoCartesian j_Y' (schemeStackMap i_Y') other.inc.left t_Y'.left)
    (x : C.X.toSchPseudofunctor.CoGrothendieck) (p : x.base) :
    ∃ (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
      (x' : C.X.toSchPseudofunctor.CoGrothendieck) (f : x' ⟶ x)
      (_ : x' ⟶ schemePointObject A.t.left),
      Etale f.base ∧ p ∈ Set.range f.base := by
  obtain ⟨T_M, t_M, T_C, fam, hpre, t_C, T_C2, g2, hg2_et, hg2_surj, r, r',
      htC_cart, htC2_et, htC2_surj, ⟨β₁⟩, ⟨β₂⟩⟩ :=
    exists_nodal_atlas_two_ambient hM ambient other t_Y htY_et htY_surj t_Y' htY'_et htY'_surj
  have : PrestableFamily fam := hpre
  have : Etale g2 := hg2_et
  let tC2 : StackInGroupoids.Hom (schemeStack T_C2) C.X := (schemeStackMap g2).vcomp t_C
  obtain ⟨x₁, f₁, hf₁_et, hf₁_surj, ⟨k₁⟩⟩ :=
    exists_etale_cover_to_atlas (Z := C) tC2 htC2_et htC2_surj x
  obtain ⟨q₁, hq₁⟩ := hf₁_surj.1 p
  let z₀ : T_C2 := k₁.base q₁
  let m₀ : T_M := (g2 ≫ fam) z₀
  obtain ⟨_, ⟨U_M₀, hUM_aff, rfl⟩, hm₀U, -⟩ :=
    T_M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ m₀) isOpen_univ
  let U_M : T_M.Opens := U_M₀
  have hz₀_pre : z₀ ∈ (g2 ≫ fam) ⁻¹ᵁ U_M := hm₀U
  obtain ⟨_, ⟨V_open₀, hV_aff, rfl⟩, hz₀V, hV_sub⟩ :=
    T_C2.isBasis_affineOpens.exists_subset_of_mem_open hz₀_pre ((g2 ≫ fam) ⁻¹ᵁ U_M).isOpen
  let V_open : T_C2.Opens := V_open₀
  have : IsAffine V_open.toScheme := hV_aff
  have : IsAffine U_M.toScheme := hUM_aff
  obtain ⟨A, hV, e_V, heV_base⟩ := exists_chart_on_affineOpen ambient other e he_eq he_ι
    t_Y i_Y j_Y hsqY t_Y' i_Y' j_Y' hsqY' t_M fam t_C htC_cart g2 r r' htC2_et β₁ β₂
    U_M V_open hV_sub
  let W_open : x₁.base.Opens := k₁.base ⁻¹ᵁ V_open
  let x' := domainCartesianLift x₁.fiber W_open.ι
  let f_open : x' ⟶ x₁ := cartesianLift x₁.fiber W_open.ι
  let f : x' ⟶ x := f_open ≫ f₁
  have hf_et : Etale f.base := by
    change Etale (W_open.ι ≫ f₁.base)
    have : Etale f₁.base := hf₁_et
    infer_instance
  have hp_range : p ∈ Set.range f.base := ⟨⟨q₁, hz₀V⟩, hq₁⟩
  have hW_sub : Set.range (W_open.ι ≫ k₁.base) ⊆ Set.range V_open.ι := by
    rintro _ ⟨y, rfl⟩; exact ⟨⟨k₁.base y.1, y.2⟩, rfl⟩
  let toV : W_open.toScheme ⟶ V_open.toScheme :=
    IsOpenImmersion.lift V_open.ι (W_open.ι ≫ k₁.base) hW_sub
  have htoV : toV ≫ V_open.ι = W_open.ι ≫ k₁.base :=
    IsOpenImmersion.lift_fac V_open.ι (W_open.ι ≫ k₁.base) hW_sub
  let toV' : x'.base ⟶ (schemePointObject A.B.t).base := toV ≫ eqToHom hV.symm
  obtain ⟨k, -, -⟩ := StackBigFlatSite.factor_over C.X.toSchPseudofunctor C.X.isGroupoid
    (f_open ≫ k₁) e_V toV' (by
      have h1 : toV' ≫ e_V.base = (toV ≫ eqToHom hV.symm) ≫ (eqToHom hV ≫ V_open.ι) :=
        congrArg (toV' ≫ ·) heV_base
      have h2 : (toV ≫ eqToHom hV.symm) ≫ (eqToHom hV ≫ V_open.ι) =
          toV ≫ ((eqToHom hV.symm ≫ eqToHom hV) ≫ V_open.ι) :=
        (Category.assoc toV (eqToHom hV.symm) _).trans
          (congrArg (toV ≫ ·) (Category.assoc (eqToHom hV.symm) (eqToHom hV) V_open.ι).symm)
      have h3 : toV ≫ ((eqToHom hV.symm ≫ eqToHom hV) ≫ V_open.ι) = toV ≫ V_open.ι :=
        congrArg (fun m => toV ≫ (m ≫ V_open.ι))
          ((eqToHom_trans hV.symm hV).trans (eqToHom_refl _ _)) |>.trans
          (congrArg (toV ≫ ·) (Category.id_comp V_open.ι))
      exact h1.trans (h2.trans (h3.trans htoV)))
  exact ⟨A, x', f, k, hf_et, hp_range⟩

/-- The nodal chart objects `{A.B.u}` over all `AffineNodalComparisonChart`s cover `Z.X` in its
restricted fppf topology. -/
theorem coversTop_affineNodalComparisonChart
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (hM : IsSeparatedDMFiniteType M)
    (ambient other : GWSmoothingAmbient π)
    (e : StackOver.Hom (StackOver.twoFibreProduct ambient.toTotal ambient.inc)
      (StackOver.twoFibreProduct other.toTotal other.inc))
    (he_eq : e.left.IsFiberwiseEquiv)
    (he_ι : @Iso ((StackOver.twoFibreProduct ambient.toTotal ambient.inc).X.toSchPseudofunctor ⟶
        C.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (StackOver.twoFibreProductFst other.toTotal other.inc).left)
      (StackOver.twoFibreProductFst ambient.toTotal ambient.inc).left)
    {T_Y : Over Ground} (t_Y : StackOver.Hom (schemeOverStack T_Y) ambient.total)
    (htY_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y.left)
    (htY_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y.left)
    {U_Y : Scheme.{0}} (i_Y : U_Y ⟶ T_Y.left) [AlgebraicGeometry.IsClosedImmersion i_Y]
    (j_Y : StackInGroupoids.Hom (schemeStack U_Y) ambient.nodes.X)
    (hsqY : IsTwoCartesian j_Y (schemeStackMap i_Y) ambient.inc.left t_Y.left)
    {T_Y' : Over Ground} (t_Y' : StackOver.Hom (schemeOverStack T_Y') other.total)
    (htY'_et : IsRepresentableWith (HoldsViaSome @Etale) t_Y'.left)
    (htY'_surj : IsRepresentableWith (HoldsViaSome @Surjective) t_Y'.left)
    {U_Y' : Scheme.{0}} (i_Y' : U_Y' ⟶ T_Y'.left) [AlgebraicGeometry.IsClosedImmersion i_Y']
    (j_Y' : StackInGroupoids.Hom (schemeStack U_Y') other.nodes.X)
    (hsqY' : IsTwoCartesian j_Y' (schemeStackMap i_Y') other.inc.left t_Y'.left) :
    let Z := StackOver.twoFibreProduct ambient.toTotal ambient.inc
    ((forget Z.X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).CoversTop
      (fun A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y' =>
        schemePointObject A.j) := by
  intro Z z
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  have hpt : ∀ p : z.base,
      ∃ (A : AffineNodalComparisonChart ambient other e T_Y t_Y U_Y i_Y j_Y T_Y' t_Y' U_Y' i_Y' j_Y')
        (z' : Z.X.toSchPseudofunctor.CoGrothendieck) (g : z' ⟶ z),
        Etale g.base ∧ p ∈ Set.range g.base ∧ Nonempty (z' ⟶ A.B.u) := by
    intro p
    obtain ⟨A, x', f, k, hf_et, hp_range⟩ :=
      exists_affineNodalComparisonChart_pointwise_cover hM ambient other e he_eq he_ι
        t_Y htY_et htY_surj i_Y j_Y hsqY t_Y' htY'_et htY'_surj i_Y' j_Y' hsqY'
        ((map ι.left).obj z) p
    let z' := domainCartesianLift z.fiber f.base
    let g : z' ⟶ z := cartesianLift z.fiber f.base
    obtain ⟨h_eq, -, -⟩ := StackBigFlatSite.factor_over C.X.toSchPseudofunctor C.X.isGroupoid
      ((map ι.left).map g) f (𝟙 _) (Category.id_comp _)
    obtain ⟨m, -, -⟩ := (terminal_arrow_iff A.B.arrow).1 A.B.cartesian z' (h_eq ≫ k)
    exact ⟨A, z', g, hf_et, hp_range, ⟨m⟩⟩
  choose A z' g hg_et hp_range hm using hpt
  have hc : Presieve.ofArrows (fun p : z.base => (z' p).base) (fun p => (g p).base) ∈
      Scheme.fppfPrecoverage z.base :=
    (Scheme.ofArrows_mem_precoverage_iff _).2
      ⟨fun p => ⟨p, hp_range p⟩, fun p =>
        letI : Etale (g p).base := hg_et p
        ⟨inferInstance, inferInstance⟩⟩
  refine Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hc)
  refine (Sieve.generate_le_iff _ _).2 ?_
  rintro _ _ ⟨p⟩
  exact ⟨z' p, g p, 𝟙 _, ⟨A p, hm p⟩, (Category.id_comp _).symm⟩

end HodgeAtoms.Stack
