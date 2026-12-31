module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_pullback_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Pulling back a closed immersion of stacks `i : Z ⟶ C` along any scheme chart `t : h_T ⟶ C`
yields a closed immersion of schemes `j : U_Z ⟶ T` fitting into a 2-Cartesian square. -/
private theorem exists_closedImmersion_pullback_of_isClosedImmersion
    {Z C : StackInGroupoids.{0}} (i : StackInGroupoids.Hom Z C) (hi : IsClosedImmersion i)
    {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) C) :
    ∃ (U_Z : Scheme.{0}) (j : U_Z ⟶ T) (_ : AlgebraicGeometry.IsClosedImmersion j)
      (toZ : StackInGroupoids.Hom (schemeStack U_Z) Z),
      IsTwoCartesian toZ (schemeStackMap j) i t := by
  obtain ⟨R, hR⟩ := hi.2.2 T t
  let U_Z : Scheme.{0} := hR.1.pullback (𝟙 (yoneda.obj T))
  let j : U_Z ⟶ T := hR.1.snd (𝟙 (yoneda.obj T))
  let ePb : IsPullback (hR.1.fst (𝟙 (yoneda.obj T))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj T)) := hR.1.isPullback (𝟙 (yoneda.obj T))
  have hj_ci : AlgebraicGeometry.IsClosedImmersion j := hR.2 _ _ _ ePb
  let eInv : R.space ⟶ yoneda.obj U_Z := ePb.lift (𝟙 R.space) R.toBase (by simp)
  let eIso : yoneda.obj U_Z ≅ R.space :=
    { hom := hR.1.fst (𝟙 (yoneda.obj T))
      inv := eInv
      hom_inv_id := ePb.hom_ext
        (by rw [Category.assoc, ePb.lift_fst, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, ePb.lift_snd, ePb.w, Category.comp_id, Category.id_comp])
      inv_hom_id := ePb.lift_fst _ _ _ }
  have hj_eq : yoneda.preimage (eIso.hom ≫ R.toBase) = j := by
    have hw : eIso.hom ≫ R.toBase = yoneda.map j := by
      have h := ePb.w
      rw [Category.comp_id] at h
      exact h
    rw [hw, Functor.preimage_map]
  have hcart := spaceRep_isTwoCartesian i t R eIso
  dsimp only at hcart
  rw [hj_eq] at hcart
  exact ⟨U_Z, j, hj_ci, _, hcart⟩

/-- Two closed immersions `j₁ : U₁ ⟶ T` and `j₂ : U₂ ⟶ T` that both present the 2-pullback of
`i : Z ⟶ C` along `t : h_T ⟶ C` have the same kernel ideal sheaf. -/
private theorem ker_eq_of_isTwoCartesian_closedImmersion
    {Z C : StackInGroupoids.{0}} {i : StackInGroupoids.Hom Z C}
    {T U₁ U₂ : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) C}
    {j₁ : U₁ ⟶ T} {j₂ : U₂ ⟶ T}
    {toZ₁ : StackInGroupoids.Hom (schemeStack U₁) Z}
    {toZ₂ : StackInGroupoids.Hom (schemeStack U₂) Z}
    (h₁ : IsTwoCartesian toZ₁ (schemeStackMap j₁) i t)
    (h₂ : IsTwoCartesian toZ₂ (schemeStackMap j₂) i t) :
    j₁.ker = j₂.ker := by
  obtain ⟨c₁, hL₁⟩ := h₁.exists_lift_isEquivalence
  obtain ⟨c₂, hL₂⟩ := h₂.exists_lift_isEquivalence
  let P := TauCeti.Stack.twoFiberProduct.{1, 0} i t
  let L₁ := TauCeti.Stack.twoFiberProduct.lift.{1, 0} i t toZ₁ (schemeStackMap j₁) c₁
  let L₂ := TauCeti.Stack.twoFiberProduct.lift.{1, 0} i t toZ₂ (schemeStackMap j₂) c₂
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₁.app c).toFunctor.IsEquivalence := fun c => hL₁ c.as
  let : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (L₂.app c).toFunctor.IsEquivalence := fun c => hL₂ c.as
  let E₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₁
  let E₂ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L₂
  let φ : (schemeStack U₁).toSchPseudofunctor ⟶ (schemeStack U₂).toSchPseudofunctor :=
    E₁.hom ≫ E₂.inv
  let ψ : (schemeStack U₂).toSchPseudofunctor ⟶ (schemeStack U₁).toSchPseudofunctor :=
    E₂.hom ≫ E₁.inv
  let eHom : U₁ ⟶ U₂ := yoneda.preimage (homOfStrongTrans φ)
  let eInv : U₂ ⟶ U₁ := yoneda.preimage (homOfStrongTrans ψ)
  have hφ : schemeStackMap eHom = φ := by
    apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  have hψ : schemeStackMap eInv = ψ := by
    apply strongTrans_eq_of_pt; intro S x; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  have hschemeInj : ∀ {X Y : Scheme.{0}} {u v : X ⟶ Y},
      schemeStackMap u = schemeStackMap v → u = v := by
    intro X Y u v huv
    apply yoneda.map_injective
    have hmap : ∀ {A B : Scheme.{0}} (w : A ⟶ B),
        homOfStrongTrans (schemeStackMap w) = yoneda.map w := by
      intro A B w; ext S x; rw [schemeStackMap_def]; rfl
    rw [← hmap u, ← hmap v, huv]
  have hφψ : φ ≫ ψ ≅ 𝟙 (schemeStack U₁).toSchPseudofunctor :=
    (α_ E₁.hom E₂.inv (E₂.hom ≫ E₁.inv)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom ((α_ E₂.inv E₂.hom E₁.inv).symm ≪≫
        Bicategory.whiskerRightIso E₂.counit E₁.inv ≪≫ λ_ E₁.inv) ≪≫ E₁.unit.symm
  have hψφ : ψ ≫ φ ≅ 𝟙 (schemeStack U₂).toSchPseudofunctor :=
    (α_ E₂.hom E₁.inv (E₁.hom ≫ E₂.inv)) ≪≫
      Bicategory.whiskerLeftIso E₂.hom ((α_ E₁.inv E₁.hom E₂.inv).symm ≪≫
        Bicategory.whiskerRightIso E₁.counit E₂.inv ≪≫ λ_ E₂.inv) ≪≫ E₂.unit.symm
  have hhom_inv : eHom ≫ eInv = 𝟙 U₁ := by
    apply hschemeInj; rw [schemeStackMap_comp_eq, schemeStackMap_id_eq, hφ, hψ]
    exact hom_schemeStack_eq_of_iso hφψ
  have hinv_hom : eInv ≫ eHom = 𝟙 U₂ := by
    apply hschemeInj; rw [schemeStackMap_comp_eq, schemeStackMap_id_eq, hψ, hφ]
    exact hom_schemeStack_eq_of_iso hψφ
  let p₂ : P ⟶ (schemeStack T).toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{1, 0} i t
  have h1snd : L₁ ≫ p₂ ≅ schemeStackMap j₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} i t toZ₁ (schemeStackMap j₁) c₁
  have h2snd : L₂ ≫ p₂ ≅ schemeStackMap j₂ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} i t toZ₂ (schemeStackMap j₂) c₂
  have hφ_snd : φ ≫ schemeStackMap j₂ ≅ schemeStackMap j₁ :=
    (α_ E₁.hom E₂.inv (schemeStackMap j₂)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom
        (Bicategory.whiskerLeftIso E₂.inv h2snd.symm ≪≫
          (α_ E₂.inv E₂.hom p₂).symm ≪≫
          Bicategory.whiskerRightIso E₂.counit p₂ ≪≫ λ_ p₂) ≪≫ h1snd
  have hj : eHom ≫ j₂ = j₁ := by
    apply hschemeInj; rw [schemeStackMap_comp_eq, hφ]
    exact hom_schemeStack_eq_of_iso hφ_snd
  have : IsIso eHom := ⟨eInv, hhom_inv, hinv_hom⟩
  rw [← hj, Scheme.Hom.ker_comp_of_isIso]

/-- For a closed immersion pullback `j : U_Z ⟶ T` of `i : Z ⟶ C` along `t : h_T ⟶ C`, the
object `t(𝟙 T)` lies in the essential image of `i_T` if and only if `j.ker = ⊥`. -/
private theorem essImage_iff_ker_eq_bot
    {Z C : StackInGroupoids.{0}} {i : StackInGroupoids.Hom Z C}
    {T U_Z : Scheme.{0}} {t : StackInGroupoids.Hom (schemeStack T) C}
    {j : U_Z ⟶ T} [AlgebraicGeometry.IsClosedImmersion j]
    {toZ : StackInGroupoids.Hom (schemeStack U_Z) Z}
    (hsq : IsTwoCartesian toZ (schemeStackMap j) i t) :
    (i.app ⟨op T⟩).toFunctor.essImage ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ↔ j.ker = ⊥ := by
  obtain ⟨cell, hcell⟩ := exists_twoCartesianCell hsq
  have hpts := (isTwoCartesianWithCell_iff_points (cell := cell)).1 hcell
  constructor
  · rintro ⟨z, ⟨hz⟩⟩
    obtain ⟨u, _, g, _⟩ := hpts.2.2 ⟨op T⟩ z ⟨⟨𝟙 T⟩⟩ hz.hom
    let s : T ⟶ U_Z := u.down.as
    have hgj : s ≫ j = 𝟙 T :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) g
    exact le_bot_iff.mp ((s.le_ker_comp j).trans_eq
      (by rw [hgj]; exact Scheme.Hom.ker_eq_bot_of_isIso (𝟙 T)))
  · intro hbot
    have hsub : IsIso j.ker.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot j.ker).2 hbot
    have htoImg : IsIso j.toImage := inferInstance
    have hjIso : IsIso j := by
      have : j.toImage ≫ j.ker.subschemeι = j := Scheme.Hom.toImage_imageι j
      rw [← this]
      infer_instance
    let s : T ⟶ U_Z := inv j
    have hsj : s ≫ j = 𝟙 T := IsIso.inv_hom_id j
    let z : Z.toSchPseudofunctor.obj ⟨op T⟩ := (toZ.app ⟨op T⟩).toFunctor.obj ⟨⟨s⟩⟩
    have hcell_s : (i.app ⟨op T⟩).toFunctor.obj z ≅
        (t.app ⟨op T⟩).toFunctor.obj ((schemeStackMap j).app ⟨op T⟩ |>.toFunctor.obj ⟨⟨s⟩⟩) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩)).app ⟨⟨s⟩⟩
    have hobj : ((schemeStackMap j).app ⟨op T⟩).toFunctor.obj ⟨⟨s⟩⟩ = ⟨⟨𝟙 T⟩⟩ := by
      change ULift.up (Discrete.mk (s ≫ j)) = ULift.up (Discrete.mk (𝟙 T))
      rw [hsj]
    rw [hobj] at hcell_s
    exact ⟨z, ⟨hcell_s⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Right cancellation of 2-Cartesian squares: if the right square and the outer rectangle are
2-Cartesian, there is a canonical lift `toCurve : A ⟶ C` making the left square 2-Cartesian. -/
private theorem exists_lift_isTwoCartesian_cancel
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
      IsTwoCartesian toCurve fam πL toBaseA := by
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
    rw [hid, Category.id_comp, ← hθ]
    calc (pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt β.hom V ((toCurve.app V).toFunctor.obj x) ≫
          (fL.app V).toFunctor.map (cellAt ε₁.hom V x)
        = (pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
          ((pB.app V).toFunctor.map (cellAt γ_inv.hom V x) ≫ cellAt θ.hom V x) := by rw [hc]
      _ = ((pB.app V).toFunctor.map (cellAt γ.hom V x) ≫
          (pB.app V).toFunctor.map (cellAt γ_inv.hom V x)) ≫ cellAt θ.hom V x := by
          rw [Category.assoc]
      _ = cellAt θ.hom V x := by rw [hmap_inv, Category.id_comp]
  have hwc := withCell_cancel hβ hρ (𝟙 (eA ≫ pB)) ε₁.hom γ hcancel_coh
  exact ⟨toCurve, isTwoCartesian_swap (isTwoCartesian_of_withCell hwc)⟩

/-- Given a nodal scheme chart `A` of `π : C ⟶ M` whose base map factors as `pU ≫ t_x ≫ π`,
the map `pU ≫ t_x : A.base ⟶ C` lifts to a scheme morphism `σ : A.base ⟶ A.curve`. -/
private theorem exists_section_of_nodalChart
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : NodalSchemeChart π.left)
    {S : Scheme.{0}} (t_x : StackInGroupoids.Hom (schemeStack S) C.X)
    (pU : A.base ⟶ S)
    (hA_toBase : A.toBase = (schemeStackMap pU).vcomp (t_x.vcomp π.left)) :
    ∃ σ : A.base ⟶ A.curve,
      Nonempty (@Iso ((schemeStack A.base).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap σ).vcomp A.toCurve) ((schemeStackMap pU).vcomp t_x)) := by
  have hA_cart : IsTwoCartesian A.toCurve (schemeStackMap A.family) π.left A.toBase :=
    ⟨A.cartesian.square, A.cartesian.apex_eq, A.cartesian.fst_heq, A.cartesian.snd_heq⟩
  obtain ⟨cA, hcA⟩ := exists_twoCartesianCell hA_cart
  let pM : (schemeStack A.base).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    schemeStackMap pU
  let tX : (schemeStack S).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := t_x
  let πL : C.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := π.left
  let a_lift : (schemeStack A.base).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := pM ≫ tX
  let toB : (schemeStack A.base).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := A.toBase
  have hθ_lift : a_lift ≫ πL ≅ 𝟙 (schemeStack A.base).toSchPseudofunctor ≫ toB :=
    α_ pM tX πL ≪≫ eqToIso hA_toBase.symm ≪≫ (λ_ toB).symm
  obtain ⟨mσ, hσ_curve, -, -⟩ :=
    exists_lift_of_withCell hcA a_lift (𝟙 (schemeStack A.base).toSchPseudofunctor) hθ_lift
  let σ : A.base ⟶ A.curve := yoneda.preimage (homOfStrongTrans mσ)
  have hσ_map : (schemeStackMap σ : (schemeStack A.base).toSchPseudofunctor ⟶
      (schemeStack A.curve).toSchPseudofunctor) = mσ := by
    apply strongTrans_eq_of_pt; intro W y; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
  let toC : (schemeStack A.curve).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor := A.toCurve
  exact ⟨σ, ⟨Bicategory.whiskerRightIso (eqToIso hσ_map) toC ≪≫ hσ_curve⟩⟩

/-- Pulling back `ambient.chart.family` along a scheme `B` mapping into a common base scheme `T`
yields a prestable family and 2-Cartesian square over `π.left`. -/
private theorem exists_nodalChart_data_on_pullback
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π)
    {S T B : Scheme.{0}} (t_M : StackInGroupoids.Hom (schemeStack S) M.X)
    (q : T ⟶ S) (r : T ⟶ ambient.chart.base) (u : B ⟶ T)
    (α : @Iso ((schemeStack T).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp ambient.chart.toBase)
      ((schemeStackMap q).vcomp (t_M.vcomp ambient.toBase.left))) :
    ∃ (curve : Scheme.{0}) (fam : curve ⟶ B)
      (toCurve : StackInGroupoids.Hom (schemeStack curve) C.X),
      PrestableFamily fam ∧
      IsTwoCartesian toCurve (schemeStackMap fam) π.left ((schemeStackMap (u ≫ q)).vcomp t_M) := by
  have : PrestableFamily ambient.chart.family := ambient.chart.prestable
  let curve : Scheme.{0} := pullback ambient.chart.family (u ≫ r)
  let fam : curve ⟶ B := pullback.snd ambient.chart.family (u ≫ r)
  have hpre : PrestableFamily fam :=
    PrestableFamily.of_isPullback (IsPullback.of_hasPullback ambient.chart.family (u ≫ r))
  let toBaseA : StackInGroupoids.Hom (schemeStack B) M.X :=
    (schemeStackMap (u ≫ q)).vcomp t_M
  let toTotalA : StackInGroupoids.Hom (schemeStack curve) ambient.total.X :=
    (schemeStackMap (pullback.fst ambient.chart.family (u ≫ r))).vcomp ambient.chart.toCurve
  have hAmb_chart_cart : IsTwoCartesian ambient.chart.toCurve
      (schemeStackMap ambient.chart.family) ambient.family.left ambient.chart.toBase :=
    ⟨ambient.chart.cartesian.square, ambient.chart.cartesian.apex_eq,
      ambient.chart.cartesian.fst_heq, ambient.chart.cartesian.snd_heq⟩
  have hOuter_X : IsTwoCartesian toTotalA (schemeStackMap fam) ambient.family.left
      ((schemeStackMap (u ≫ r)).vcomp ambient.chart.toBase) :=
    isTwoCartesian_paste_left hAmb_chart_cart
      (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback ambient.chart.family (u ≫ r)))
      rfl rfl
  let uT : (schemeStack B).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    schemeStackMap u
  let rM : (schemeStack T).toSchPseudofunctor ⟶
      (schemeStack ambient.chart.base).toSchPseudofunctor := schemeStackMap r
  let qM : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    schemeStackMap q
  let fA : (schemeStack ambient.chart.base).toSchPseudofunctor ⟶
      ambient.base.X.toSchPseudofunctor := ambient.chart.toBase
  let tM' : (schemeStack S).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := t_M
  let pBase : M.X.toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor := ambient.toBase.left
  let tMB : (schemeStack S).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor := tM' ≫ pBase
  let uqM : (schemeStack B).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
    schemeStackMap (u ≫ q)
  let bot_X' : (schemeStack B).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor :=
    (schemeStackMap (u ≫ r)).vcomp ambient.chart.toBase
  let bot_C' : (schemeStack B).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor :=
    toBaseA.vcomp ambient.toBase.left
  have hbot_iso : bot_X' ≅ bot_C' := by
    have e1 : bot_X' ≅ uT ≫ (rM ≫ fA) :=
      eqToIso (by dsimp [bot_X', uT, rM, fA]; rw [schemeStackMap_comp_eq]; rfl) ≪≫ α_ uT rM fA
    have huq : uT ≫ qM = uqM := by
      dsimp [uT, qM, uqM]; exact (schemeStackMap_comp_eq u q).symm
    have e2 : uT ≫ (qM ≫ tMB) ≅ bot_C' :=
      (α_ uT qM tMB).symm ≪≫ Bicategory.whiskerRightIso (eqToIso huq) tMB ≪≫
        (α_ uqM tM' pBase).symm
    exact e1 ≪≫ Bicategory.whiskerLeftIso uT α ≪≫ e2
  have hOuter : IsTwoCartesian toTotalA (schemeStackMap fam) ambient.family.left
      (toBaseA.vcomp ambient.toBase.left) :=
    isTwoCartesian_of_iso_bottom hbot_iso hOuter_X
  obtain ⟨toCurve, hcart⟩ := exists_lift_isTwoCartesian_cancel ambient.cartesian hOuter
  exact ⟨curve, fam, toCurve, hpre, hcart⟩

/-- Two fibrewise fully faithful morphisms of stacks into the same target `C` that have the same
essential image on every fibre are related by a fibrewise equivalence over `C`. -/
private theorem exists_equiv_of_fullyFaithful_essImage_eq
    {Z Z' C : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom Z C) (i' : StackInGroupoids.Hom Z' C)
    (hi : ∀ S : Scheme.{0},
      (i.app ⟨op S⟩).toFunctor.Faithful ∧ (i.app ⟨op S⟩).toFunctor.Full)
    (hi' : ∀ S : Scheme.{0},
      (i'.app ⟨op S⟩).toFunctor.Faithful ∧ (i'.app ⟨op S⟩).toFunctor.Full)
    (hess₁ : ∀ (S : Scheme.{0}) (z : Z.toSchPseudofunctor.obj ⟨op S⟩),
      (i'.app ⟨op S⟩).toFunctor.essImage ((i.app ⟨op S⟩).toFunctor.obj z))
    (hess₂ : ∀ (S : Scheme.{0}) (z' : Z'.toSchPseudofunctor.obj ⟨op S⟩),
      (i.app ⟨op S⟩).toFunctor.essImage ((i'.app ⟨op S⟩).toFunctor.obj z')) :
    ∃ e : StackInGroupoids.Hom Z Z',
      (∀ S : Scheme.{0}, (e.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso (Z.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (e.vcomp i') i) := by
  classical
  have : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, (i.app V).toFunctor.Faithful := fun ⟨⟨S⟩⟩ => (hi S).1
  have : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, (i.app V).toFunctor.Full := fun ⟨⟨S⟩⟩ => (hi S).2
  have : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, (i'.app V).toFunctor.Faithful := fun ⟨⟨S⟩⟩ => (hi' S).1
  have : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ, (i'.app V).toFunctor.Full := fun ⟨⟨S⟩⟩ => (hi' S).2
  let obj : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ), Z.toSchPseudofunctor.obj V →
      Z'.toSchPseudofunctor.obj V := fun ⟨⟨S⟩⟩ z => (hess₁ S z).choose
  let θ : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : Z.toSchPseudofunctor.obj V),
      (i'.app V).toFunctor.obj (obj V z) ≅ (i.app V).toFunctor.obj z :=
    fun ⟨⟨S⟩⟩ z => (hess₁ S z).choose_spec.some
  let appF : ∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
      Z.toSchPseudofunctor.obj V ⥤ Z'.toSchPseudofunctor.obj V := fun V =>
    { obj := obj V
      map := fun {x y} f =>
        (i'.app V).toFunctor.preimage ((θ V x).hom ≫ (i.app V).toFunctor.map f ≫ (θ V y).inv)
      map_id := fun x => (i'.app V).toFunctor.map_injective (by simp)
      map_comp := fun {x y z} f g => (i'.app V).toFunctor.map_injective (by simp) }
  have happF_map : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : Z.toSchPseudofunctor.obj V}
      (f : x ⟶ y), (i'.app V).toFunctor.map ((appF V).map f) =
      (θ V x).hom ≫ (i.app V).toFunctor.map f ≫ (θ V y).inv := fun V _ _ f =>
    (i'.app V).toFunctor.map_preimage _
  let natIso : ∀ {U V : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : U ⟶ V),
      (Z.toSchPseudofunctor.map f).toFunctor ⋙ (appF V) ≅
        (appF U) ⋙ (Z'.toSchPseudofunctor.map f).toFunctor := fun {U V} f =>
    NatIso.ofComponents
      (fun x =>
        let targetIso : (i'.app V).toFunctor.obj (obj V ((Z.toSchPseudofunctor.map f).toFunctor.obj x)) ≅
            (i'.app V).toFunctor.obj ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x)) :=
          (θ V ((Z.toSchPseudofunctor.map f).toFunctor.obj x)) ≪≫
            (Cat.Hom.toNatIso (i.naturality f)).app x ≪≫
            (C.toSchPseudofunctor.map f).toFunctor.mapIso (θ U x).symm ≪≫
            ((Cat.Hom.toNatIso (i'.naturality f)).app (obj U x)).symm
        { hom := (i'.app V).toFunctor.preimage targetIso.hom
          inv := (i'.app V).toFunctor.preimage targetIso.inv
          hom_inv_id := (i'.app V).toFunctor.map_injective (by simp)
          inv_hom_id := (i'.app V).toFunctor.map_injective (by simp) })
      (fun {x y} m => (i'.app V).toFunctor.map_injective (by
        simp only [Functor.comp_map, Functor.map_comp, Functor.map_preimage, Iso.trans_hom,
          Iso.symm_hom, Functor.mapIso_hom, happF_map, Category.assoc]
        have h1 : (i.app V).toFunctor.map ((Z.toSchPseudofunctor.map f).toFunctor.map m) ≫
            ((Cat.Hom.toNatIso (i.naturality f)).app y).hom =
            ((Cat.Hom.toNatIso (i.naturality f)).app x).hom ≫
            (C.toSchPseudofunctor.map f).toFunctor.map ((i.app U).toFunctor.map m) :=
          ((Cat.Hom.toNatIso (i.naturality f)).hom.naturality m)
        have h2 : (C.toSchPseudofunctor.map f).toFunctor.map ((i'.app U).toFunctor.map ((appF U).map m)) ≫
            ((Cat.Hom.toNatIso (i'.naturality f)).app (obj U y)).inv =
            ((Cat.Hom.toNatIso (i'.naturality f)).app (obj U x)).inv ≫
            (i'.app V).toFunctor.map ((Z'.toSchPseudofunctor.map f).toFunctor.map ((appF U).map m)) :=
          ((Cat.Hom.toNatIso (i'.naturality f)).inv.naturality ((appF U).map m))
        simp only [Iso.inv_hom_id_assoc]
        rw [← Category.assoc ((i.app V).toFunctor.map _), h1, Category.assoc]
        rw [← Category.assoc ((C.toSchPseudofunctor.map f).toFunctor.map _),
          ← Functor.map_comp]
        have h3 : (i.app U).toFunctor.map m ≫ (θ U y).inv =
            (θ U x).inv ≫ (i'.app U).toFunctor.map ((appF U).map m) := by
          rw [happF_map]; simp
        rw [h3, Functor.map_comp, Category.assoc, h2]))
  have hnat_map : ∀ {U V : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : U ⟶ V) (x : Z.toSchPseudofunctor.obj U),
      (i'.app V).toFunctor.map ((natIso f).hom.app x) =
      (θ V ((Z.toSchPseudofunctor.map f).toFunctor.obj x)).hom ≫
        ((i.naturality f).hom.toNatTrans.app x) ≫
        (C.toSchPseudofunctor.map f).toFunctor.map (θ U x).inv ≫
        ((i'.naturality f).inv.toNatTrans.app (obj U x)) := fun f x => by
    simp [natIso]
  let e : Z.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor :=
    { app := fun V => Cat.Hom.ofFunctor (appF V)
      naturality := fun f => Cat.Hom.isoMk (natIso f)
      naturality_naturality := fun {U V f g} η => by
        cases f; cases g
        obtain ⟨⟨rfl⟩⟩ := η
        change Z.toSchPseudofunctor.map₂ (𝟙 _) ▷ _ ≫ _ = _ ≫ _ ◁ Z'.toSchPseudofunctor.map₂ (𝟙 _)
        rw [Z.toSchPseudofunctor.map₂_id, Z'.toSchPseudofunctor.map₂_id]
        simp
      naturality_id := fun U => by
        apply Cat.Hom₂.ext; ext x
        apply (i'.app U).toFunctor.map_injective
        have hi_id : ((i.naturality (𝟙 U)).hom.toNatTrans.app x) ≫
            ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) =
            (i.app U).toFunctor.map ((Z.toSchPseudofunctor.mapId U).hom.toNatTrans.app x) := by
          have h := congrArg (fun m => m.toNatTrans.app x) (i.naturality_id U)
          change ((i.naturality (𝟙 U)).hom.toNatTrans.app x) ≫
              ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) =
            (i.app U).toFunctor.map ((Z.toSchPseudofunctor.mapId U).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ 𝟙 _ at h
          simpa only [Category.comp_id] using h
        have hi'_id : ((i'.naturality (𝟙 U)).hom.toNatTrans.app (obj U x)) ≫
            ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            (i'.app U).toFunctor.map ((Z'.toSchPseudofunctor.mapId U).hom.toNatTrans.app (obj U x)) := by
          have h := congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality_id U)
          change ((i'.naturality (𝟙 U)).hom.toNatTrans.app (obj U x)) ≫
              ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            (i'.app U).toFunctor.map ((Z'.toSchPseudofunctor.mapId U).hom.toNatTrans.app (obj U x)) ≫
              𝟙 _ ≫ 𝟙 _ at h
          simpa only [Category.comp_id] using h
        have hi'_inv : ((i'.naturality (𝟙 U)).inv.toNatTrans.app (obj U x)) ≫
            (i'.app U).toFunctor.map ((Z'.toSchPseudofunctor.mapId U).hom.toNatTrans.app (obj U x)) =
            ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) := by
          rw [← hi'_id, ← Category.assoc]
          have hcanc : ((i'.naturality (𝟙 U)).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality (𝟙 U)).hom.toNatTrans.app (obj U x)) = 𝟙 _ :=
            congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality (𝟙 U)).inv_hom_id
          rw [hcanc, Category.id_comp]
        have hC_nat : (C.toSchPseudofunctor.map (𝟙 U)).toFunctor.map (θ U x).inv ≫
            ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) ≫ (θ U x).inv :=
          ((C.toSchPseudofunctor.mapId U).hom.toNatTrans.naturality (θ U x).inv)
        let eU : Z.toSchPseudofunctor.obj U ⟶ Z'.toSchPseudofunctor.obj U :=
          Cat.Hom.ofFunctor (appF U)
        have hlhs : (i'.app U).toFunctor.map
              (((Cat.Hom.isoMk (natIso (𝟙 U))).hom ≫
                eU ◁ (Z'.toSchPseudofunctor.mapId U).hom).toNatTrans.app x) =
            (i'.app U).toFunctor.map ((natIso (𝟙 U)).hom.app x) ≫
            (i'.app U).toFunctor.map ((Z'.toSchPseudofunctor.mapId U).hom.toNatTrans.app (obj U x)) := by
          change (i'.app U).toFunctor.map
            ((natIso (𝟙 U)).hom.app x ≫ (Z'.toSchPseudofunctor.mapId U).hom.toNatTrans.app (obj U x)) = _
          exact CategoryTheory.Functor.map_comp _ _ _
        have hrhs : (i'.app U).toFunctor.map
              (((Z.toSchPseudofunctor.mapId U).hom ▷ eU ≫
                (λ_ eU).hom ≫ (ρ_ eU).inv).toNatTrans.app x) =
            (i'.app U).toFunctor.map ((appF U).map ((Z.toSchPseudofunctor.mapId U).hom.toNatTrans.app x)) := by
          change (i'.app U).toFunctor.map
            ((appF U).map ((Z.toSchPseudofunctor.mapId U).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _) = _
          simp only [Category.comp_id]
        rw [hlhs, hrhs, hnat_map (𝟙 U) x, happF_map, Category.assoc, Category.assoc, Category.assoc,
          hi'_inv, hC_nat, ← Category.assoc ((i.naturality (𝟙 U)).hom.toNatTrans.app x), hi_id]
      naturality_comp := fun {U V W} f g => by
        apply Cat.Hom₂.ext; ext x
        apply (i'.app W).toFunctor.map_injective
        have hi_comp : ((i.naturality (f ≫ g)).hom.toNatTrans.app x) ≫
            ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) =
            (i.app W).toFunctor.map ((Z.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
            ((i.naturality g).hom.toNatTrans.app ((Z.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((i.naturality f).hom.toNatTrans.app x) := by
          have h := congrArg (fun m => m.toNatTrans.app x) (i.naturality_comp f g)
          change ((i.naturality (f ≫ g)).hom.toNatTrans.app x) ≫
              ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) =
            (i.app W).toFunctor.map ((Z.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ ((i.naturality g).hom.toNatTrans.app ((Z.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
              𝟙 _ ≫ (C.toSchPseudofunctor.map g).toFunctor.map ((i.naturality f).hom.toNatTrans.app x) ≫ 𝟙 _ at h
          simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h
        have hi'_comp : ((i'.naturality (f ≫ g)).hom.toNatTrans.app (obj U x)) ≫
            ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) ≫
            ((i'.naturality g).hom.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).hom.toNatTrans.app (obj U x)) := by
          have h := congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality_comp f g)
          change ((i'.naturality (f ≫ g)).hom.toNatTrans.app (obj U x)) ≫
              ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) ≫
              𝟙 _ ≫ ((i'.naturality g).hom.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) ≫
              𝟙 _ ≫ (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).hom.toNatTrans.app (obj U x)) ≫ 𝟙 _ at h
          simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h
        have hi'_inv : ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) =
            ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
            ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) := by
          have h1 := congrArg (fun m => ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫ m ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x)))) hi'_comp
          have hcanc1 : ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality (f ≫ g)).hom.toNatTrans.app (obj U x)) = 𝟙 _ :=
            congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality (f ≫ g)).inv_hom_id
          have hcanc2 : (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).hom.toNatTrans.app (obj U x)) ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) = 𝟙 _ := by
            have hinvf : ((i'.naturality f).hom.toNatTrans.app (obj U x)) ≫
                ((i'.naturality f).inv.toNatTrans.app (obj U x)) = 𝟙 _ :=
              congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality f).hom_inv_id
            rw [← CategoryTheory.Functor.map_comp, hinvf, CategoryTheory.Functor.map_id]
          have hcanc3 : ((i'.naturality g).hom.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) ≫
              ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) = 𝟙 _ :=
            congrArg (fun m => m.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x)))
              (i'.naturality g).hom_inv_id
          have hl : ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫
              (((i'.naturality (f ≫ g)).hom.toNatTrans.app (obj U x)) ≫
              ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x)))) ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) =
              ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) := by
            simp only [← Category.assoc, hcanc1, Category.id_comp]
          have hr : ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫
              ((i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) ≫
              ((i'.naturality g).hom.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).hom.toNatTrans.app (obj U x))) ≫
              (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
              ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) =
              ((i'.naturality (f ≫ g)).inv.toNatTrans.app (obj U x)) ≫
              (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) := by
            simp only [Category.assoc]
            rw [← Category.assoc ((C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).hom.toNatTrans.app _)),
              hcanc2, Category.id_comp, hcanc3]
            exact congrArg _ (Category.comp_id _)
          exact (hr.symm.trans h1.symm).trans hl
        have hC_nat : (C.toSchPseudofunctor.map (f ≫ g)).toFunctor.map (θ U x).inv ≫
            ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i'.app U).toFunctor.obj (obj U x))) =
            ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((i.app U).toFunctor.obj x)) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((C.toSchPseudofunctor.map f).toFunctor.map (θ U x).inv) :=
          ((C.toSchPseudofunctor.mapComp f g).hom.toNatTrans.naturality (θ U x).inv)
        have hi'_g_nat : (C.toSchPseudofunctor.map g).toFunctor.map ((i'.app V).toFunctor.map ((natIso f).hom.app x)) ≫
            ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) =
            ((i'.naturality g).inv.toNatTrans.app (obj V ((Z.toSchPseudofunctor.map f).toFunctor.obj x))) ≫
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.map g).toFunctor.map ((natIso f).hom.app x)) :=
          ((i'.naturality g).inv.toNatTrans.naturality ((natIso f).hom.app x))
        have hlhs : (i'.app W).toFunctor.map
              (((Cat.Hom.isoMk (natIso (f ≫ g))).hom ≫
                Cat.Hom.ofFunctor (appF U) ◁ (Z'.toSchPseudofunctor.mapComp f g).hom).toNatTrans.app x) =
            (i'.app W).toFunctor.map ((natIso (f ≫ g)).hom.app x) ≫
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) := by
          change (i'.app W).toFunctor.map
            ((natIso (f ≫ g)).hom.app x ≫ (Z'.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app (obj U x)) = _
          exact CategoryTheory.Functor.map_comp _ _ _
        have hrhs : (i'.app W).toFunctor.map
              (((Z.toSchPseudofunctor.mapComp f g).hom ▷ Cat.Hom.ofFunctor (appF W) ≫
                (α_ (Z.toSchPseudofunctor.map f) (Z.toSchPseudofunctor.map g) (Cat.Hom.ofFunctor (appF W))).hom ≫
                Z.toSchPseudofunctor.map f ◁ (Cat.Hom.isoMk (natIso g)).hom ≫
                (α_ (Z.toSchPseudofunctor.map f) (Cat.Hom.ofFunctor (appF V)) (Z'.toSchPseudofunctor.map g)).inv ≫
                (Cat.Hom.isoMk (natIso f)).hom ▷ Z'.toSchPseudofunctor.map g ≫
                (α_ (Cat.Hom.ofFunctor (appF U)) (Z'.toSchPseudofunctor.map f) (Z'.toSchPseudofunctor.map g)).hom).toNatTrans.app x) =
            (i'.app W).toFunctor.map ((appF W).map ((Z.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x)) ≫
            (i'.app W).toFunctor.map ((natIso g).hom.app ((Z.toSchPseudofunctor.map f).toFunctor.obj x)) ≫
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.map g).toFunctor.map ((natIso f).hom.app x)) := by
          change (i'.app W).toFunctor.map
            ((appF W).map ((Z.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
              𝟙 _ ≫ (natIso g).hom.app ((Z.toSchPseudofunctor.map f).toFunctor.obj x) ≫
              𝟙 _ ≫ (Z'.toSchPseudofunctor.map g).toFunctor.map ((natIso f).hom.app x) ≫ 𝟙 _) = _
          simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_comp]
        have htail : (C.toSchPseudofunctor.map g).toFunctor.map ((i.naturality f).hom.toNatTrans.app x) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((C.toSchPseudofunctor.map f).toFunctor.map (θ U x).inv) ≫
            (C.toSchPseudofunctor.map g).toFunctor.map ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
            ((i'.naturality g).inv.toNatTrans.app ((Z'.toSchPseudofunctor.map f).toFunctor.obj (obj U x))) =
            (C.toSchPseudofunctor.map g).toFunctor.map (θ V ((Z.toSchPseudofunctor.map f).toFunctor.obj x)).inv ≫
            ((i'.naturality g).inv.toNatTrans.app (obj V ((Z.toSchPseudofunctor.map f).toFunctor.obj x))) ≫
            (i'.app W).toFunctor.map ((Z'.toSchPseudofunctor.map g).toFunctor.map ((natIso f).hom.app x)) := by
          rw [← hi'_g_nat, hnat_map f x]
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          rw [← Category.assoc ((C.toSchPseudofunctor.map g).toFunctor.map (θ V _).inv),
            ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
            Category.id_comp]
        rw [hlhs, hrhs, hnat_map (f ≫ g) x, Category.assoc, Category.assoc, Category.assoc, hi'_inv]
        rw [← Category.assoc ((C.toSchPseudofunctor.map (f ≫ g)).toFunctor.map _), hC_nat, Category.assoc]
        rw [← Category.assoc ((i.naturality (f ≫ g)).hom.toNatTrans.app x), hi_comp, Category.assoc, Category.assoc]
        rw [happF_map, hnat_map g, Category.assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, htail]
        simp only [Category.assoc] }
  have hθ_iso : e ≫ i' ≅ i :=
    Pseudofunctor.StrongTrans.isoMk
      (fun V => Cat.Hom.isoMk (NatIso.ofComponents (θ V) (fun {x y} m => by
        change (i'.app V).toFunctor.map ((appF V).map m) ≫ (θ V y).hom =
          (θ V x).hom ≫ (i.app V).toFunctor.map m
        rw [happF_map]; simp)))
      (fun {U V} f => by
        apply Cat.Hom₂.ext; ext x
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        change (θ V ((Z.toSchPseudofunctor.map f).toFunctor.obj x)).hom ≫
            ((i.naturality f).hom.toNatTrans.app x) =
          ((i'.app V).toFunctor.map ((natIso f).hom.app x) ≫
            ((i'.naturality f).hom.toNatTrans.app (obj U x))) ≫
            (C.toSchPseudofunctor.map f).toFunctor.map (θ U x).hom
        rw [hnat_map f x, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
        have hcanc : ((i'.naturality f).inv.toNatTrans.app (obj U x)) ≫
            ((i'.naturality f).hom.toNatTrans.app (obj U x)) = 𝟙 _ :=
          congrArg (fun m => m.toNatTrans.app (obj U x)) (i'.naturality f).inv_hom_id
        rw [← Category.assoc ((i'.naturality f).inv.toNatTrans.app _), hcanc, Category.id_comp,
          ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
        exact (congrArg _ (Category.comp_id _)).symm)
  refine ⟨e, fun S => ?_, ⟨hθ_iso⟩⟩
  have hfaith : (appF ⟨op S⟩).Faithful := ⟨fun {x y} f g hfg => by
    apply (i.app ⟨op S⟩).toFunctor.map_injective
    have h1 := congrArg (i'.app ⟨op S⟩).toFunctor.map hfg
    rw [happF_map, happF_map] at h1
    exact (cancel_mono (θ ⟨op S⟩ y).inv).1 ((cancel_epi (θ ⟨op S⟩ x).hom).1 h1)⟩
  have hfull : (appF ⟨op S⟩).Full := ⟨fun {x y} g => by
    obtain ⟨f, hf⟩ := (i.app ⟨op S⟩).toFunctor.map_surjective
      ((θ ⟨op S⟩ x).inv ≫ (i'.app ⟨op S⟩).toFunctor.map g ≫ (θ ⟨op S⟩ y).hom)
    refine ⟨f, (i'.app ⟨op S⟩).toFunctor.map_injective ?_⟩
    rw [happF_map, hf]
    simp⟩
  have hess : (appF ⟨op S⟩).EssSurj := ⟨fun z' => by
    obtain ⟨z, ⟨hz⟩⟩ := hess₂ S z'
    let iso_img : (i'.app ⟨op S⟩).toFunctor.obj (obj ⟨op S⟩ z) ≅
        (i'.app ⟨op S⟩).toFunctor.obj z' :=
      θ ⟨op S⟩ z ≪≫ hz
    exact ⟨z, ⟨{
      hom := (i'.app ⟨op S⟩).toFunctor.preimage iso_img.hom
      inv := (i'.app ⟨op S⟩).toFunctor.preimage iso_img.inv
      hom_inv_id := (i'.app ⟨op S⟩).toFunctor.map_injective (by simp)
      inv_hom_id := (i'.app ⟨op S⟩).toFunctor.map_injective (by simp) }⟩⟩⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- Any two smoothing ambients of the same family `π : C ⟶ M` produce canonically equivalent
pulled-back nodal substacks `Z ≃ Z'` over `C`. -/
theorem gwSmoothingAmbient_nodalSubstack_equiv
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient other : GWSmoothingAmbient π) :
    let Z := StackOver.twoFibreProduct ambient.toTotal ambient.inc
    let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
    let Z' := StackOver.twoFibreProduct other.toTotal other.inc
    let ι' := StackOver.twoFibreProductFst other.toTotal other.inc
    ∃ (e : StackOver.Hom Z Z'),
      (∀ S : Scheme.{0}, (e.left.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.X.toSchPseudofunctor) (G := C.X.toSchPseudofunctor))
        (e.left.vcomp ι'.left) ι.left) := by
  let Z := StackOver.twoFibreProduct ambient.toTotal ambient.inc
  let ι := StackOver.twoFibreProductFst ambient.toTotal ambient.inc
  let Z' := StackOver.twoFibreProduct other.toTotal other.inc
  let ι' := StackOver.twoFibreProductFst other.toTotal other.inc
  have hIncCI : IsClosedImmersion ambient.inc.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff 2 ambient.inc.left).mp ambient.regular).1
  have hIncCI' : IsClosedImmersion other.inc.left :=
    ((isStackRegularClosedImmersionOfCodimension_iff 2 other.inc.left).mp other.regular).1
  have hιCI : IsClosedImmersion ι.left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian ambient.toTotal.left ambient.inc.left)
      hIncCI
  have hιCI' : IsClosedImmersion ι'.left :=
    isRepresentableWith_fst_of_isTwoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian other.toTotal.left other.inc.left)
      hIncCI'
  -- Step 1: On any test scheme `S` and object `x : C(S)`, `ι` and `ι'` have the same essential image.
  have hess_iff : ∀ (S : Scheme.{0}) (x : C.X.toSchPseudofunctor.obj ⟨op S⟩),
      (ι.left.app ⟨op S⟩).toFunctor.essImage x ↔ (ι'.left.app ⟨op S⟩).toFunctor.essImage x := by
    intro S x
    let t_x : StackInGroupoids.Hom (schemeStack S) C.X :=
      Pseudofunctor.yonedaPullbackObj C.X.toSchPseudofunctor S x
    have hx_iso : (t_x.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ x :=
      (Cat.Hom.toNatIso (C.X.toSchPseudofunctor.mapId ⟨op S⟩)).app x
    obtain ⟨U_S, j_S, hjS_ci, toZ_S, hsq_S⟩ :=
      exists_closedImmersion_pullback_of_isClosedImmersion ι.left hιCI t_x
    obtain ⟨U'_S, j'_S, hj'S_ci, toZ'_S, hsq'_S⟩ :=
      exists_closedImmersion_pullback_of_isClosedImmersion ι'.left hιCI' t_x
    -- Show `j_S.ker = j'_S.ker` by pulling back to affine opens of a smooth cover `q : T ⟶ S`.
    have hBaseSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.chart.toBase :=
      ⟨ambient.etale.1, ambient.etale.2.1, fun T s => by
        obtain ⟨R, π', hπ'⟩ := ambient.etale.2.2 T s
        exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
    let V_amb : SmoothAtlas ambient.base.X.toSchPseudofunctor :=
      ⟨ambient.chart.base, ambient.chart.toBase, hBaseSmooth, ambient.covers⟩
    let t_M : StackInGroupoids.Hom (schemeStack S) M.X := t_x.vcomp π.left
    obtain ⟨R, π_R, hqSmooth, hqSurj⟩ :=
      SmoothAtlas.atlasPullback_smooth_surj_etale_presentation ambient.base.X V_amb
        (t_M.vcomp ambient.toBase.left)
    let T : Scheme.{0} := π_R.U
    let q : T ⟶ S := yoneda.preimage (π_R.a ≫ R.toBase)
    have : Smooth q := hqSmooth
    have : Surjective q := hqSurj
    let f_amb : (schemeStack ambient.chart.base).toSchPseudofunctor ⟶
        ambient.base.X.toSchPseudofunctor := ambient.chart.toBase
    let g_base : (schemeStack S).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor :=
      t_M.vcomp ambient.toBase.left
    let m : (schemeStack T).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} f_amb g_base :=
      (ofPresheafHom π_R.a : (schemeStack T).toSchPseudofunctor ⟶
        Pseudofunctor.ofPresheaf.{1} R.space) ≫ R.bicategoricalEquivalence.hom
    let m₁ : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack ambient.chart.base).toSchPseudofunctor :=
      m ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} f_amb g_base
    let r : T ⟶ ambient.chart.base := yoneda.preimage (homOfStrongTrans m₁)
    have hr : (schemeStackMap r : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack ambient.chart.base).toSchPseudofunctor) = m₁ := by
      apply strongTrans_eq_of_pt; intro W y; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
    have hq_map : (schemeStackMap q : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor) =
        (ofPresheafHom π_R.a : (schemeStack T).toSchPseudofunctor ⟶
          Pseudofunctor.ofPresheaf.{1} R.space) ≫ ofPresheafHom R.toBase := by
      apply strongTrans_eq_of_pt; intro W y; rw [schemeStackMap_def, yoneda.map_preimage]; rfl
    let α : @Iso ((schemeStack T).toSchPseudofunctor ⟶ ambient.base.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap r).vcomp ambient.chart.toBase)
        ((schemeStackMap q).vcomp (t_M.vcomp ambient.toBase.left)) :=
      Bicategory.whiskerRightIso (eqToIso hr) f_amb ≪≫
        α_ m (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f_amb g_base) f_amb ≪≫
        Bicategory.whiskerLeftIso m (TauCeti.Stack.twoFiberProduct.iso.{1, 0} f_amb g_base) ≪≫
        (α_ m (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f_amb g_base) g_base).symm ≪≫
        Bicategory.whiskerRightIso
          (α_ (ofPresheafHom π_R.a) R.bicategoricalEquivalence.hom
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f_amb g_base) ≪≫
            Bicategory.whiskerLeftIso (ofPresheafHom π_R.a) R.bicategoricalEquivalenceToBase ≪≫
            eqToIso hq_map.symm)
          g_base
    let p_aff : ∀ U_T : T.affineOpens, U_T.val.toScheme ⟶ S := fun U_T => U_T.val.ι ≫ q
    have : ∀ U_T : T.affineOpens, Flat (p_aff U_T) := fun U_T => by
      dsimp [p_aff]; infer_instance
    have hcov : ∀ s : S, ∃ (U_T : T.affineOpens) (y : U_T.val.toScheme), p_aff U_T y = s := by
      intro s
      obtain ⟨t, ht⟩ := hqSurj.1 s
      obtain ⟨U₀, hU₀aff, htU₀, -⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (U := ⊤) (x := t) trivial
      exact ⟨⟨U₀, hU₀aff⟩, ⟨t, htU₀⟩, ht⟩
    have hker_local : ∀ U_T : T.affineOpens,
        j_S.ker.comap (p_aff U_T) = j'_S.ker.comap (p_aff U_T) := by
      intro U_T
      have : IsAffine U_T.val.toScheme := U_T.property
      obtain ⟨curve, fam, toCurve, hpre, hA_cart⟩ :=
        exists_nodalChart_data_on_pullback ambient t_M q r U_T.val.ι α
      obtain ⟨sqA, hapexA, hfstA, hsndA⟩ := hA_cart
      let A : NodalSchemeChart π.left :=
        { base := U_T.val.toScheme
          baseCompact := inferInstance
          baseQuasiSeparated := inferInstance
          curve := curve
          toBase := (schemeStackMap (p_aff U_T)).vcomp t_M
          toCurve := toCurve
          family := fam
          prestable := hpre
          cartesian := TwoCartesianSquareAt.mk sqA hapexA hfstA hsndA }
      -- Lift `p_aff U_T ≫ t_x` to a section `σ : A.base ⟶ A.curve`.
      let pU : U_T.val.toScheme ⟶ S := p_aff U_T
      let a_lift : (schemeStack U_T.val.toScheme).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
        (schemeStackMap pU).vcomp t_x
      obtain ⟨σ, ⟨hσ_iso⟩⟩ := exists_section_of_nodalChart A t_x pU rfl
      -- Pull back `ι` and `ι'` to `A.curve`, where both kernels equal `singularLocus`.
      obtain ⟨U_A, j_A, hjA_ci, toZ_A, hsq_A⟩ :=
        exists_closedImmersion_pullback_of_isClosedImmersion ι.left hιCI A.toCurve
      obtain ⟨U'_A, j'_A, hj'A_ci, toZ'_A, hsq'_A⟩ :=
        exists_closedImmersion_pullback_of_isClosedImmersion ι'.left hιCI' A.toCurve
      let Vtop : A.base.affineOpens := ⟨⊤, isAffineOpen_top A.base⟩
      have hkerA := gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus
        ambient A j_A toZ_A hsq_A Vtop
      have hkerA' := gwSmoothingAmbient_nodalChart_pullback_ker_eq_singularLocus
        other A j'_A toZ'_A hsq'_A Vtop
      have hkerA_eq : j_A.ker = j'_A.ker := by
        have htop_eq : (j_A ∣_ (A.family ⁻¹ᵁ ⊤)).ker = (j'_A ∣_ (A.family ⁻¹ᵁ ⊤)).ker :=
          hkerA.trans hkerA'.symm
        have h1 := Scheme.IdealSheafData.ker_eq_comap_of_isPullback j_A
          (isPullback_morphismRestrict j_A (A.family ⁻¹ᵁ ⊤))
        have h2 := Scheme.IdealSheafData.ker_eq_comap_of_isPullback j'_A
          (isPullback_morphismRestrict j'_A (A.family ⁻¹ᵁ ⊤))
        rw [h1, h2] at htop_eq
        have hcovTop : ∀ x : A.curve, ∃ (_ : Unit) (y : (A.family ⁻¹ᵁ ⊤).toScheme),
            (A.family ⁻¹ᵁ ⊤).ι y = x := fun x => ⟨(), ⟨x, trivial⟩, rfl⟩
        exact le_antisymm
          (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : Unit => (A.family ⁻¹ᵁ ⊤).ι)
            hcovTop _ _ fun _ => htop_eq.le)
          (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : Unit => (A.family ⁻¹ᵁ ⊤).ι)
            hcovTop _ _ fun _ => htop_eq.symm.le)
      -- Pull back along `σ` and `pU`: both give 2-Cartesian squares over `(ι, a_lift)`.
      have hpb_jS_pU : IsTwoCartesian
          ((schemeStackMap (pullback.fst j_S pU)).vcomp toZ_S)
          (schemeStackMap (pullback.snd j_S pU)) ι.left a_lift :=
        isTwoCartesian_paste_left hsq_S
          (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback j_S pU)) rfl rfl
      have hpb_jA_σ : IsTwoCartesian
          ((schemeStackMap (pullback.fst j_A σ)).vcomp toZ_A)
          (schemeStackMap (pullback.snd j_A σ)) ι.left a_lift :=
        isTwoCartesian_of_iso_bottom hσ_iso
          (isTwoCartesian_paste_left hsq_A
            (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback j_A σ)) rfl rfl)
      have hpb_j'S_pU : IsTwoCartesian
          ((schemeStackMap (pullback.fst j'_S pU)).vcomp toZ'_S)
          (schemeStackMap (pullback.snd j'_S pU)) ι'.left a_lift :=
        isTwoCartesian_paste_left hsq'_S
          (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback j'_S pU)) rfl rfl
      have hpb_j'A_σ : IsTwoCartesian
          ((schemeStackMap (pullback.fst j'_A σ)).vcomp toZ'_A)
          (schemeStackMap (pullback.snd j'_A σ)) ι'.left a_lift :=
        isTwoCartesian_of_iso_bottom hσ_iso
          (isTwoCartesian_paste_left hsq'_A
            (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback j'_A σ)) rfl rfl)
      have h1 : (pullback.snd j_S pU).ker = j_S.ker.comap pU :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback j_S (IsPullback.of_hasPullback j_S pU).flip
      have h2 : (pullback.snd j_A σ).ker = j_A.ker.comap σ :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback j_A (IsPullback.of_hasPullback j_A σ).flip
      have h3 : (pullback.snd j'_S pU).ker = j'_S.ker.comap pU :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback j'_S (IsPullback.of_hasPullback j'_S pU).flip
      have h4 : (pullback.snd j'_A σ).ker = j'_A.ker.comap σ :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback j'_A (IsPullback.of_hasPullback j'_A σ).flip
      rw [← h1, ker_eq_of_isTwoCartesian_closedImmersion hpb_jS_pU hpb_jA_σ, h2, hkerA_eq,
        ← h4, ← ker_eq_of_isTwoCartesian_closedImmersion hpb_j'S_pU hpb_j'A_σ, h3]
    have hker_eq : j_S.ker = j'_S.ker :=
      le_antisymm
        (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection p_aff hcov _ _ fun a =>
          (hker_local a).le)
        (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection p_aff hcov _ _ fun a =>
          (hker_local a).symm.le)
    calc (ι.left.app ⟨op S⟩).toFunctor.essImage x
        ↔ (ι.left.app ⟨op S⟩).toFunctor.essImage ((t_x.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) :=
          ⟨fun ⟨z, ⟨hz⟩⟩ => ⟨z, ⟨hz ≪≫ hx_iso.symm⟩⟩, fun ⟨z, ⟨hz⟩⟩ => ⟨z, ⟨hz ≪≫ hx_iso⟩⟩⟩
      _ ↔ j_S.ker = ⊥ := essImage_iff_ker_eq_bot hsq_S
      _ ↔ j'_S.ker = ⊥ := by rw [hker_eq]
      _ ↔ (ι'.left.app ⟨op S⟩).toFunctor.essImage ((t_x.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) :=
          (essImage_iff_ker_eq_bot hsq'_S).symm
      _ ↔ (ι'.left.app ⟨op S⟩).toFunctor.essImage x :=
          ⟨fun ⟨z, ⟨hz⟩⟩ => ⟨z, ⟨hz ≪≫ hx_iso⟩⟩, fun ⟨z, ⟨hz⟩⟩ => ⟨z, ⟨hz ≪≫ hx_iso.symm⟩⟩⟩
  -- Step 2: Build the equivalence `e : Z.X ⟶ Z'.X` over `C.X` and lift to `StackOver.Hom Z Z'`.
  obtain ⟨eX, heX_eq, ⟨heX_iso⟩⟩ := exists_equiv_of_fullyFaithful_essImage_eq ι.left ι'.left
    (isClosedImmersion_fibrewise_fullyFaithful ι.left hιCI)
    (isClosedImmersion_fibrewise_fullyFaithful ι'.left hιCI')
    (fun S z => (hess_iff S ((ι.left.app ⟨op S⟩).toFunctor.obj z)).1 ⟨z, ⟨Iso.refl _⟩⟩)
    (fun S z' => (hess_iff S ((ι'.left.app ⟨op S⟩).toFunctor.obj z')).2 ⟨z', ⟨Iso.refl _⟩⟩)
  have hbase : eX.vcomp Z'.toBase = Z.toBase := by
    have h1 : (eX.vcomp ι'.left).vcomp C.toBase = ι.left.vcomp C.toBase :=
      hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) heX_iso C.toBase)
    exact (congrArg (fun k => eX.vcomp k) (Over.w ι').symm).trans
      ((vcomp_assoc_schemeStack eX ι'.left C.toBase).trans
        (h1.trans (Over.w ι)))
  exact ⟨Over.homMk eX hbase, heX_eq, ⟨heX_iso⟩⟩

end HodgeAtoms.Stack
