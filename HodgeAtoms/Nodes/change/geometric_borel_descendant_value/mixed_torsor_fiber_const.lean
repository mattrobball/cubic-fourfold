module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.proper_integral_to_affine_const
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Constancy of torsor-map ratio along a proper integral scheme fiber -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry Limits
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- For a commutative group object `G` in `Over S`, the action of two points of `G` on any
point of a `G`-module object commutes. -/
private theorem comm_smul_smul {S : Scheme.{0}} {G E : Over S} [GrpObj G] [IsCommMonObj G]
    [ModObj G E] {U : Over S} (h g : U ⟶ G) (e : U ⟶ E) :
    letI : MulAction (U ⟶ G) (U ⟶ E) := CategoryTheory.Hom.mulAction U
    h • (g • e) = g • (h • e) := by
  let _ : MulAction (U ⟶ G) (U ⟶ E) := CategoryTheory.Hom.mulAction U
  rw [smul_smul, smul_smul]
  have hcomm : h * g = g * h := by
    change lift h g ≫ μ[G] = lift g h ≫ μ[G]
    have hbraid : lift g h ≫ (β_ G G).hom = lift h g := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← hbraid, Category.assoc, IsCommMonObj.mul_comm]
  rw [hcomm]

/-- Pulling back a `G`-action on `U`-valued points along a morphism `y : V ⟶ U` acts on both
factors. -/
private theorem comp_smul_hom {S : Scheme.{0}} {G E : Over S} [MonObj G] [ModObj G E]
    {V U : Over S} (y : V ⟶ U) (g : U ⟶ G) (e : U ⟶ E) :
    letI : MulAction (U ⟶ G) (U ⟶ E) := CategoryTheory.Hom.mulAction U
    letI : MulAction (V ⟶ G) (V ⟶ E) := CategoryTheory.Hom.mulAction V
    y ≫ (g • e) = (y ≫ g) • (y ≫ e) := by
  change y ≫ lift g e ≫ γ[G, E] = lift (y ≫ g) (y ≫ e) ≫ γ[G, E]
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- Naturality of a transformation `α : R ⟶ const t` after applying a functor `E`. -/
private theorem map_comp_eq_of_nat_const {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (R : C ⥤ D) (E_fun : D ⥤ E) {t : D} (α : R ⟶ (Functor.const C).obj t)
    {x y : C} (φ : x ⟶ y) :
    E_fun.map (R.map φ) ≫ E_fun.map (α.app y) = E_fun.map (α.app x) := by
  rw [← E_fun.map_comp]
  exact congrArg E_fun.map ((α.naturality φ).trans (Category.comp_id (f := (α.app x : R.obj x ⟶ t))))

/-- Equivariant transport of a constant ratio `g₀` along a morphism of `G`-torsors over `Spec ℂ`. -/
private theorem fiber_const_finish {G E₁ E₂ E₃ : Over S0}
    [GrpObj G] [IsCommMonObj G] [ModObj G E₁] [ModObj G E₂] [ModObj G E₃]
    {s : Over.mk (𝟙 S0) ⟶ E₁} {m : E₁ ⟶ E₂}
    {r₁ r₂ : E₁ ⟶ E₃} {p₁ p₂ : E₂ ⟶ E₃}
    [IsModHom G p₁] [IsModHom G p₂]
    {yX : Over.mk (𝟙 S0) ⟶ E₂} {h g₀ : Over.mk (𝟙 S0) ⟶ G}
    (hm1 : m ≫ p₁ = r₁) (hm2 : m ≫ p₂ = r₂)
    (hh : letI : MulAction (Over.mk (𝟙 S0) ⟶ G) (Over.mk (𝟙 S0) ⟶ E₂) :=
        CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
      h • yX = s ≫ m)
    (hg : letI : MulAction (Over.mk (𝟙 S0) ⟶ G) (Over.mk (𝟙 S0) ⟶ E₃) :=
        CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
      yX ≫ p₁ = g₀ • (yX ≫ p₂)) :
    letI : MulAction (Over.mk (𝟙 S0) ⟶ G) (Over.mk (𝟙 S0) ⟶ E₃) :=
      CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
    s ≫ r₁ = g₀ • (s ≫ r₂) := by
  let _ : MulAction (Over.mk (𝟙 S0) ⟶ G) (Over.mk (𝟙 S0) ⟶ E₂) :=
    CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
  let _ : MulAction (Over.mk (𝟙 S0) ⟶ G) (Over.mk (𝟙 S0) ⟶ E₃) :=
    CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
  calc
    s ≫ r₁ = s ≫ m ≫ p₁ := by rw [hm1]
    _ = (s ≫ m) ≫ p₁ := (Category.assoc _ _ _).symm
    _ = (h • yX) ≫ p₁ := by rw [hh]
    _ = h • (yX ≫ p₁) := IsModHom.map_smul (M := G) p₁ h yX
    _ = h • (g₀ • (yX ≫ p₂)) := by rw [hg]
    _ = g₀ • (h • (yX ≫ p₂)) := comm_smul_smul h g₀ (yX ≫ p₂)
    _ = g₀ • ((h • yX) ≫ p₂) := by rw [← IsModHom.map_smul (M := G) p₂ h yX]
    _ = g₀ • ((s ≫ m) ≫ p₂) := by rw [hh]
    _ = g₀ • (s ≫ m ≫ p₂) := by rw [Category.assoc]
    _ = g₀ • (s ≫ r₂) := by rw [hm2]

/-- Two morphisms in `H.CoGrothendieck` with the same source and target that lift the same
scheme morphism under `totalProj H` have equal `Over S0` base morphisms. -/
private theorem base_eq_of_totalProj_isHomLift
    {H : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {x y : H.CoGrothendieck} {a b : Scheme.{0}} (f : a ⟶ b)
    (φ ψ : x ⟶ y)
    (hφ : (totalProj H).IsHomLift f φ) (hψ : (totalProj H).IsHomLift f ψ) :
    φ.base = ψ.base := by
  apply Over.OverMorphism.ext
  have := hφ
  have := hψ
  have h1 := IsHomLift.fac (totalProj H) f φ
  have h2 := IsHomLift.fac (totalProj H) f ψ
  have hdom := IsHomLift.domain_eq (totalProj H) f φ
  have hcod := IsHomLift.codomain_eq (totalProj H) f φ
  have h12 : eqToHom hdom.symm ≫ φ.base.left ≫ eqToHom hcod =
      eqToHom hdom.symm ≫ ψ.base.left ≫ eqToHom hcod :=
    h1.symm.trans h2
  have h' := congrArg (eqToHom hdom ≫ · ≫ eqToHom hcod.symm) h12
  simpa [Category.assoc] using h'

/-- The inverse of `ofSliceMapComparisonTransport` is vertical under `CoGrothendieck.forget H`. -/
private theorem ofSliceMapComparisonTransport_inv_forget
    {F_P H : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F_P.obj ⟨U⟩))
    (hHG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F_P.IsStack (Scheme.fppfTopology.over S0))
    (hHS : H.IsStack (Scheme.fppfTopology.over S0))
    (α : F_P ⟶ H)
    (q : StackOver.Hom (StackOver.ofSlice F_P hFG hFS) (StackOver.ofSlice H hHG hHS))
    (hq : q = StackOver.ofSliceMap hFG hHG hFS hHS α)
    (y : (sliceExtension F_P).CoGrothendieck) :
    ∃ h : ((Pseudofunctor.CoGrothendieck.map α).obj ((sliceExtensionTotalComparison F_P).obj y)).base =
        ((sliceExtensionTotalComparison H).obj ((Pseudofunctor.CoGrothendieck.map q.left).obj y)).base,
      (Pseudofunctor.CoGrothendieck.forget H).map
        ((ofSliceMapComparisonTransport hFG hHG hFS hHS α q hq).inv.app y) = eqToHom h := by
  subst hq
  rw [ofSliceMapComparisonTransport_rfl]
  let b0 := ((sliceExtensionTotalComparison F_P).obj y).base
  let compRaw := StackOver.ofSliceMapComparison hFG hHG hFS hHS α
  have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 b0) (compRaw.hom.app y) :=
    StackOver.ofSliceMapComparison_vertical hFG hHG hFS hHS α y
  have hfac := IsHomLift.fac (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hdom := IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hcod := IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hhom_eq : (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.hom.app y) =
      eqToHom (hdom.trans hcod.symm) := by
    have h' := congrArg (eqToHom hdom ≫ · ≫ eqToHom hcod.symm) hfac
    simpa [Category.assoc] using h'.symm
  refine ⟨hcod.trans hdom.symm, ?_⟩
  have hid : (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.hom.app y) ≫
      (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.inv.app y) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, compRaw.hom_inv_id_app y, CategoryTheory.Functor.map_id]
  rw [hhom_eq] at hid
  have h' := congrArg (eqToHom (hcod.trans hdom.symm) ≫ ·) hid
  simpa [Category.assoc] using h'

/-- Given a trivialization `eTriv` of `tZ(Y.structureMap)` and the 2-cell `comm`, constructs an
isomorphism `eY : trivialTorsorFunctor(Y) ≅ R.obj pYC` whose underlying scheme map is `eqToHom`. -/
private theorem fiber_const_trivial_iso
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (rep : (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
    (tZ : (schemeStack S0).toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor)
    (htZ : ∀ (T : Scheme.{0}) (x : T ⟶ S0),
      ∃ (e : (sliceExtensionTotalComparison (quotientSlice (T1).X (Over.mk (𝟙 S0)))).obj
          ⟨T, (tZ.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅
        (trivialTorsorFunctor T1).obj (Over.mk x))
        (h : _ = _),
        (totalProj (quotientSlice (T1).X (Over.mk (𝟙 S0)))).map e.hom = eqToHom h)
    (fst : (StackOver.ofSlice
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).X.toSchPseudofunctor ⟶
      (stackActionQuotient T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).X.toSchPseudofunctor)
    (comm : fst ≫ ((stackActionQuotientForget T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).left :
        (stackActionQuotient T1
          (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
          (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).X.toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor) ≅
      ((StackOver.ofSlice
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).toBase :
        _ ⟶ (schemeStack S0).toSchPseudofunctor) ≫ tZ)
    (sb : (schemeStack S0).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor)
    (θmix : fst ≫ ((stackActionQuotientForget T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).left :
        _ ⟶ (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor) ≅
      (((StackOver.ofSlice
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).toBase :
        _ ⟶ (schemeStack S0).toSchPseudofunctor) ≫ sb) ≫
      (a.classifying.left : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor)) :
    let Z := schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)
    let P := stackActionQuotientSlicePresentation T1 Z.stack Z.action
    let q := stackActionQuotientForget T1 Z.stack Z.action
    let c := Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let OZ := StackOver.ofSlice Z.stack.val Z.stack.property.1 Z.stack.property.2
    let toB : OZ.X.toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor := OZ.toBase
    let qL : (stackActionQuotient T1 Z.stack Z.action).X.toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := q.left
    let cL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := a.classifying.left
    let ψmix : OZ.X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
      twoFibreProductLift.{0, 1} qL cL fst (toB ≫ sb) θmix
    let idY_fib : Z.stack.val.obj ⟨op Y.over⟩ :=
      (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op Y.over⟩) rep.symm)).toFunctor.obj ⟨⟨𝟙 Y.over⟩⟩
    let idY : OZ.X.toSchPseudofunctor.obj ⟨op Y.scheme⟩ := SliceExtension.mk Y.structureMap idY_fib
    let pYC : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map ψmix).obj ⟨Y.scheme, idY⟩
    ∃ (eY : (trivialTorsorFunctor T1).obj Y.over ≅ R.obj pYC)
      (hY : ((trivialTorsorFunctor T1).obj Y.over).base.left = (R.obj pYC).base.left),
      (eY.hom.base).left = eqToHom hY := by
  intro Z P q c W R OZ toB qL cL ψmix idY_fib idY pYC
  let H := quotientSlice (T1).X (Over.mk (𝟙 S0))
  let hP := stackActionQuotient_isStack T1 Z.stack Z.action P.1 P.2.val P.2.property
  let hHgrp : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
    inferInstanceAs (IsGroupoid (QuotientStackObj (T1).X (Over.mk (𝟙 S0)) U.unop))
  let hHs : H.IsStack (Scheme.fppfTopology.over S0) := quotientSlice_isStack (T1).X (Over.mk (𝟙 S0))
  obtain ⟨eTriv, hTriv_base, hTriv⟩ := htZ Y.scheme Y.structureMap
  let c_pYC := c.obj pYC
  let e1 : R.obj pYC ≅ (sliceExtensionTotalComparison H).obj
      ⟨Y.scheme, (qL.app ⟨op Y.scheme⟩).toFunctor.obj ((fst.app ⟨op Y.scheme⟩).toFunctor.obj idY)⟩ :=
    (stackActionQuotientSlicePresentationForgetIso T1 Z.stack Z.action).symm.app
        ((sliceExtensionTotalComparison P.1).obj c_pYC) ≪≫
      (stackActionQuotientForgetComparison (r := 1) Z.stack Z.action).symm.app c_pYC
  let e2_fib : (qL.app ⟨op Y.scheme⟩).toFunctor.obj ((fst.app ⟨op Y.scheme⟩).toFunctor.obj idY) ≅
      (tZ.app ⟨op Y.scheme⟩).toFunctor.obj ⟨⟨Y.structureMap⟩⟩ :=
    { hom := (comm.hom.as.app ⟨op Y.scheme⟩).toNatTrans.app idY
      inv := (comm.inv.as.app ⟨op Y.scheme⟩).toNatTrans.app idY
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op Y.scheme⟩).toNatTrans.app idY) comm.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op Y.scheme⟩).toNatTrans.app idY) comm.inv_hom_id }
  let e2 : (sliceExtensionTotalComparison H).obj
        ⟨Y.scheme, (qL.app ⟨op Y.scheme⟩).toFunctor.obj ((fst.app ⟨op Y.scheme⟩).toFunctor.obj idY)⟩ ≅
      (sliceExtensionTotalComparison H).obj
        ⟨Y.scheme, (tZ.app ⟨op Y.scheme⟩).toFunctor.obj ⟨⟨Y.structureMap⟩⟩⟩ :=
    (sliceExtensionTotalComparison H).mapIso
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) Y.scheme).mapIso e2_fib)
  let eY : (trivialTorsorFunctor T1).obj Y.over ≅ R.obj pYC :=
    eTriv.symm ≪≫ e2.symm ≪≫ e1.symm
  have hcomp_inv : ∃ h, (Pseudofunctor.CoGrothendieck.forget H).map
      ((stackActionQuotientForgetComparison (r := 1) Z.stack Z.action).inv.app c_pYC) =
      eqToHom h := by
    obtain ⟨h, hh⟩ := ofSliceMapComparisonTransport_inv_forget hP.1 hHgrp hP.2 hHs
      (stackActionQuotientSliceForget T1 Z.stack Z.action) q
      (stackActionQuotientForget_eq (r := 1) Z.stack Z.action) c_pYC
    refine ⟨h, ?_⟩
    rw [stackActionQuotientForgetComparison_eq (r := 1) Z.stack Z.action]
    exact hh
  obtain ⟨hinv_eq, hcomp_inv_eq⟩ := hcomp_inv
  have h1 : ∃ h, (totalProj H).map e1.hom = eqToHom h := by
    have ha := stackActionQuotientSlicePresentationForgetIso_inv_base T1 Z.stack Z.action
      ((sliceExtensionTotalComparison P.1).obj c_pYC)
    have h1a : (totalProj H).map
        ((stackActionQuotientSlicePresentationForgetIso T1 Z.stack Z.action).inv.app
          ((sliceExtensionTotalComparison P.1).obj c_pYC)) =
        eqToHom (congrArg Over.left (Functor.congr_obj P.2.property
          ((sliceExtensionTotalComparison P.1).obj c_pYC))) :=
      (congrArg (Over.forget S0).map ha).trans (CategoryTheory.eqToHom_map (Over.forget S0) _)
    have h1b : (totalProj H).map
        ((stackActionQuotientForgetComparison (r := 1) Z.stack Z.action).inv.app c_pYC) =
        eqToHom (congrArg Over.left hinv_eq) :=
      (congrArg (Over.forget S0).map hcomp_inv_eq).trans (CategoryTheory.eqToHom_map (Over.forget S0) _)
    refine ⟨(congrArg Over.left (Functor.congr_obj P.2.property
      ((sliceExtensionTotalComparison P.1).obj c_pYC))).trans (congrArg Over.left hinv_eq), ?_⟩
    change (totalProj H).map
      ((stackActionQuotientSlicePresentationForgetIso T1 Z.stack Z.action).inv.app _ ≫
        (stackActionQuotientForgetComparison (r := 1) Z.stack Z.action).inv.app c_pYC) = _
    rw [CategoryTheory.Functor.map_comp, h1a, h1b, eqToHom_trans]
  obtain ⟨h1_eq, h1_map⟩ := h1
  have h2 : ∃ h, (totalProj H).map e2.hom = eqToHom h := by
    have hb := sliceExtensionTotalComparison_map_base_left H
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) Y.scheme).map e2_fib.hom)
    let hA : (totalProj H).obj ((sliceExtensionTotalComparison H).obj
        ⟨Y.scheme, (qL.app ⟨op Y.scheme⟩).toFunctor.obj ((fst.app ⟨op Y.scheme⟩).toFunctor.obj idY)⟩) =
        Y.scheme := ((Pseudofunctor.CoGrothendieck.map qL).obj c_pYC).fiber.2
    let hB : (totalProj H).obj ((sliceExtensionTotalComparison H).obj
        ⟨Y.scheme, (tZ.app ⟨op Y.scheme⟩).toFunctor.obj ⟨⟨Y.structureMap⟩⟩⟩) =
        Y.scheme := ((tZ.app ⟨op Y.scheme⟩).toFunctor.obj ⟨⟨Y.structureMap⟩⟩).2
    change eqToHom hA.symm ≫ (totalProj H).map e2.hom ≫ eqToHom hB = 𝟙 Y.scheme at hb
    refine ⟨hA.trans hB.symm, ?_⟩
    have h' := congrArg (eqToHom hA ≫ · ≫ eqToHom hB.symm) hb
    simpa [Category.assoc, eqToHom_trans] using h'
  obtain ⟨h2_eq, h2_map⟩ := h2
  have h123_eq : (totalProj H).obj (R.obj pYC) =
      (totalProj H).obj ((trivialTorsorFunctor T1).obj Y.over) :=
    (h1_eq.trans h2_eq).trans hTriv_base
  have h123 : (totalProj H).map (e1.hom ≫ e2.hom ≫ eTriv.hom) = eqToHom h123_eq := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, h1_map, h2_map, hTriv,
      eqToHom_trans, eqToHom_trans]
  refine ⟨eY, h123_eq.symm, ?_⟩
  have hinv : (totalProj H).map eY.hom ≫ (totalProj H).map (e1.hom ≫ e2.hom ≫ eTriv.hom) =
      𝟙 ((totalProj H).obj ((trivialTorsorFunctor T1).obj Y.over)) := by
    rw [← CategoryTheory.Functor.map_comp]
    have hid : eY.hom ≫ (e1.hom ≫ e2.hom ≫ eTriv.hom) = 𝟙 _ := by
      dsimp only [eY]
      simp [Category.assoc]
    rw [hid, CategoryTheory.Functor.map_id]
  rw [h123] at hinv
  have h' := congrArg (· ≫ eqToHom h123_eq.symm) hinv
  simpa [Category.assoc] using h'

/-- Any `Spec ℂ`-point `xF` of `a.mixed q` lying over `bpoint` admits a morphism in the total
category of `a.mixed q` to the universal family `pYC` over `Y`, whose base scheme map is a
complex point `yX : ComplexPoint Y.over`. -/
private theorem fiber_const_point_mor_exists
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (bpoint : ComplexPoint a.pair.quotient)
    (rep : (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
    (tZ : (schemeStack S0).toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor)
    (fst : (StackOver.ofSlice
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).X.toSchPseudofunctor ⟶
      (stackActionQuotient T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).X.toSchPseudofunctor)
    (comm : fst ≫ ((stackActionQuotientForget T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).left :
        _ ⟶ (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor) ≅
      ((StackOver.ofSlice
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).toBase :
        _ ⟶ (schemeStack S0).toSchPseudofunctor) ≫ tZ)
    (isEquiv : ∀ b : Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (((stackActionQuotientForget T1
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action).left).app ⟨b⟩).toFunctor
          (tZ.app ⟨b⟩).toFunctor
          ((StackOver.ofSlice
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).X.toSchPseudofunctor.obj ⟨b⟩)).obj
        { fst := (fst.app ⟨b⟩).toFunctor
          snd := ((StackOver.ofSlice
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.1
            (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.property.2).toBase.app ⟨b⟩).toFunctor
          iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨b⟩) }).IsEquivalence)
    (lamU : @CategoryTheory.Iso ((schemeStack S0).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor) _
      ((schemeStackMap bpoint.left : (schemeStack S0).toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≫
      (a.classifying.left : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor)) tZ)
    (xF : (a.mixed (stackActionQuotientForget T1
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack
        (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).action)).X.toSchPseudofunctor.obj ⟨op S0⟩)
    (hxsnd : xF.snd.down.as = bpoint.left) :
    let Z := schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)
    let q := stackActionQuotientForget T1 Z.stack Z.action
    let OZ := StackOver.ofSlice Z.stack.val Z.stack.property.1 Z.stack.property.2
    let toB : OZ.X.toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor := OZ.toBase
    let qL : (stackActionQuotient T1 Z.stack Z.action).X.toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := q.left
    let cL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := a.classifying.left
    let sb : (schemeStack S0).toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor := schemeStackMap bpoint.left
    let θmix : fst ≫ qL ≅ (toB ≫ sb) ≫ cL :=
      comm ≪≫ Bicategory.whiskerLeftIso toB lamU.symm ≪≫
        (Bicategory.associator toB sb cL).symm
    let ψmix : OZ.X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
      twoFibreProductLift.{0, 1} qL cL fst (toB ≫ sb) θmix
    let idY_fib : Z.stack.val.obj ⟨op Y.over⟩ :=
      (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
        K.obj ⟨op Y.over⟩) rep.symm)).toFunctor.obj ⟨⟨𝟙 Y.over⟩⟩
    let idY : OZ.X.toSchPseudofunctor.obj ⟨op Y.scheme⟩ := SliceExtension.mk Y.structureMap idY_fib
    let pYC : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map ψmix).obj ⟨Y.scheme, idY⟩
    ∃ (yX : ComplexPoint Y.over)
      (φx : (⟨S0, xF⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) ⟶ pYC),
      φx.base = yX.left := by
  intro Z q OZ toB qL cL sb θmix ψmix idY_fib idY pYC
  have hxF_snd : xF.snd = ⟨⟨bpoint.left⟩⟩ :=
    ULift.ext (Discrete.ext hxsnd)
  let lamU_pt : (cL.app ⟨op S0⟩).toFunctor.obj ⟨⟨bpoint.left⟩⟩ ≅
      (tZ.app ⟨op S0⟩).toFunctor.obj ⟨⟨𝟙 S0⟩⟩ :=
    { hom := (lamU.hom.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩
      inv := (lamU.inv.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩) lamU.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩) lamU.inv_hom_id }
  let obj_x : CategoricalPullback (qL.app ⟨op S0⟩).toFunctor (tZ.app ⟨op S0⟩).toFunctor :=
    { fst := xF.fst
      snd := ⟨⟨𝟙 S0⟩⟩
      iso := xF.iso ≪≫ (cL.app ⟨op S0⟩).toFunctor.mapIso (eqToIso hxF_snd) ≪≫ lamU_pt }
  let Fpb := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (qL.app ⟨op S0⟩).toFunctor (tZ.app ⟨op S0⟩).toFunctor
      (OZ.X.toSchPseudofunctor.obj ⟨op S0⟩)).obj
    { fst := (fst.app ⟨op S0⟩).toFunctor
      snd := (toB.app ⟨op S0⟩).toFunctor
      iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm ⟨op S0⟩) }
  have : Fpb.IsEquivalence := isEquiv (op S0)
  let zX : OZ.X.toSchPseudofunctor.obj ⟨op S0⟩ := Fpb.objPreimage obj_x
  let ePb : Fpb.obj zX ≅ obj_x := Fpb.objObjPreimageIso obj_x
  have hzX_base : ((toB.app ⟨op S0⟩).toFunctor.obj zX) = ⟨⟨𝟙 S0⟩⟩ :=
    congrArg (fun w => ULift.up (Discrete.mk w)) (Discrete.eq_of_hom ePb.hom.snd)
  let θx_hom : xF ⟶ (ψmix.app ⟨op S0⟩).toFunctor.obj zX :=
    { fst := ePb.inv.fst
      snd := eqToHom (hxF_snd.trans (by
        change ULift.up (Discrete.mk bpoint.left) =
          ULift.up (Discrete.mk (((toB.app ⟨op S0⟩).toFunctor.obj zX).down.as ≫ bpoint.left))
        rw [hzX_base, Category.id_comp]))
      w := by
        have hw := ePb.inv.w
        dsimp only [Fpb, obj_x, ψmix, θmix, lamU_pt] at hw ⊢
        have hcomp := twoFibreProductLift_app_obj_iso_hom qL cL fst
          (toB ≫ sb) θmix ⟨op S0⟩ zX
        rw [hcomp]
        have hsnd_inv : ePb.inv.snd = eqToHom hzX_base.symm := by
          have hsub : ∀ {u v : (schemeStack S0).toSchPseudofunctor.obj ⟨op S0⟩}
              (f g : u ⟶ v), f = g := by
            intro u v f g
            rcases f with ⟨hf⟩
            rcases g with ⟨hg⟩
            rfl
          exact hsub _ _
        rw [hsnd_inv] at hw
        have hFpb_iso : (Fpb.obj zX).iso.hom = (comm.hom.as.app ⟨op S0⟩).toNatTrans.app zX := by
          change ((Pseudofunctor.StrongTrans.isoApp comm ⟨op S0⟩).hom).toNatTrans.app zX = _
          rw [Pseudofunctor.StrongTrans.isoApp_hom]
        rw [hFpb_iso] at hw
        simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom] at hw
        have hcomm_eq :
            ((θmix.hom.as.app ⟨op S0⟩).toNatTrans.app zX) =
              (comm.hom.as.app ⟨op S0⟩).toNatTrans.app zX ≫
              (lamU.inv.as.app ⟨op S0⟩).toNatTrans.app ((toB.app ⟨op S0⟩).toFunctor.obj zX) ≫
              𝟙 _ := by
          rfl
        rw [hcomm_eq]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [← Category.assoc, hw, Category.assoc]
        have hcancel_gen : ∀ (w : (schemeStack S0).toSchPseudofunctor.obj ⟨op S0⟩)
            (hw : w = ⟨⟨𝟙 S0⟩⟩),
            ((tZ.app ⟨op S0⟩).toFunctor.map (eqToHom hw.symm)) ≫
              (lamU.inv.as.app ⟨op S0⟩).toNatTrans.app w =
            (lamU.inv.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩ ≫
              ((cL.app ⟨op S0⟩).toFunctor.map (eqToHom (by
                change ULift.up (Discrete.mk bpoint.left) =
                  ULift.up (Discrete.mk (w.down.as ≫ bpoint.left))
                rw [hw, Category.id_comp]))) := by
          rintro _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
          exact (Category.comp_id _).symm
        have hcancel := hcancel_gen ((toB.app ⟨op S0⟩).toFunctor.obj zX) hzX_base
        rw [Category.assoc, Category.assoc, hcancel]
        have hlam : lamU_pt.hom ≫ (lamU.inv.as.app ⟨op S0⟩).toNatTrans.app ⟨⟨𝟙 S0⟩⟩ = 𝟙 _ :=
          lamU_pt.hom_inv_id
        rw [← Category.assoc lamU_pt.hom, hlam, Category.id_comp]
        rw [← CategoryTheory.Functor.map_comp, eqToHom_trans] }
  have hzX_g : zX.1.base = Over.mk (𝟙 S0) := by
    have h1 := SliceExtension.base_eq zX
    have h2 : SliceExtension.g zX = 𝟙 S0 := by
      change ((toB.app ⟨op S0⟩).toFunctor.obj zX).down.as = 𝟙 S0
      rw [hzX_base]
    rw [h1, h2]
  let zX_pt : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over)).obj ⟨op (Over.mk (𝟙 S0))⟩ :=
    (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
      K.obj ⟨op (Over.mk (𝟙 S0))⟩) rep)).toFunctor.obj
      ((eqToHom (congrArg (fun U : Over S0 => Z.stack.val.obj ⟨op U⟩) hzX_g)).toFunctor.obj zX.1.fiber)
  let yX : ComplexPoint Y.over := zX_pt.down.as
  have hmor_rep :
      ∃ fS : (sliceExtensionTotalComparison Z.stack.val).obj ⟨S0, zX⟩ ⟶
          (sliceExtensionTotalComparison Z.stack.val).obj ⟨Y.scheme, idY⟩,
        fS.base = eqToHom hzX_g ≫ yX := by
    let F := Z.stack.val
    let x1 : F.CoGrothendieck := (sliceExtensionTotalComparison F).obj ⟨S0, zX⟩
    let x2 : F.CoGrothendieck := (sliceExtensionTotalComparison F).obj ⟨Y.scheme, idY⟩
    have hfib : x1.fiber ⟶ (F.map (eqToHom hzX_g ≫ yX).op.toLoc).toFunctor.obj x2.fiber := by
      have hgen : ∀ {K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
          (hK : K = Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over))
          (U : Over S0) (hU : U = Over.mk (𝟙 S0)) (a : K.obj ⟨op U⟩),
          let b : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over)).obj ⟨op (Over.mk (𝟙 S0))⟩ :=
            (eqToHom (congrArg (fun (M : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
              M.obj ⟨op (Over.mk (𝟙 S0))⟩) hK)).toFunctor.obj
              ((eqToHom (congrArg (fun V : Over S0 => K.obj ⟨op V⟩) hU)).toFunctor.obj a)
          let idFib : K.obj ⟨op Y.over⟩ :=
            (eqToHom (congrArg (fun (M : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
              M.obj ⟨op Y.over⟩) hK.symm)).toFunctor.obj ⟨⟨𝟙 Y.over⟩⟩
          Nonempty (a ⟶ (K.map (eqToHom hU ≫ b.down.as).op.toLoc).toFunctor.obj idFib) := by
        rintro K rfl U rfl a
        exact ⟨Discrete.eqToHom (by
          change a.down.as = (𝟙 _ ≫ a.down.as) ≫ 𝟙 Y.over
          rw [Category.id_comp, Category.comp_id])⟩
      exact (hgen rep x1.base hzX_g x1.fiber).some
    exact ⟨⟨eqToHom hzX_g ≫ yX, hfib⟩, rfl⟩
  obtain ⟨fS, hfS⟩ := hmor_rep
  have : (sliceExtensionTotalComparison Z.stack.val).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence Z.stack.val
  obtain ⟨ψz, hψz⟩ := (sliceExtensionTotalComparison Z.stack.val).map_surjective fS
  have hψz_base : ψz.base = yX.left := by
    have hb := sliceExtensionTotalComparison_map_base_left Z.stack.val ψz
    rw [hψz, hfS] at hb
    simpa [eqToHom_map] using hb.symm
  let φx : (⟨S0, xF⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) ⟶ pYC :=
    (Pseudofunctor.CoGrothendieck.ι (a.mixed q).X.toSchPseudofunctor S0).map θx_hom ≫
      (Pseudofunctor.CoGrothendieck.map ψmix).map ψz
  refine ⟨yX, φx, ?_⟩
  change 𝟙 S0 ≫ ψz.base = yX.left
  rw [Category.id_comp, hψz_base]

/-- Given a morphism `φx : ⟨S0, xF⟩ ⟶ pYC` lying over `yX.left` and a trivialization `eY` of
`R.obj pYC` over `Y.over`, the transported point `s ≫ E.map (R.map φx)` and the pulled-back
section `yX ≫ sY` lie in the same torsor fiber of `R.obj pYC`. -/
private theorem fiber_const_proj_eq
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (bpoint : ComplexPoint a.pair.quotient) :
    let Z := schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)
    let P := stackActionQuotientSlicePresentation T1 Z.stack Z.action
    let q := stackActionQuotientForget T1 Z.stack Z.action
    let c := Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let E := torsorTotalSpace T1 ⋙ Mod.forget (D := Over S0) (T1).X
    ∀ (pYC : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck)
      (hpbase : pYC.base = Y.scheme)
      (eY : (trivialTorsorFunctor T1).obj Y.over ≅ R.obj pYC)
      (hY : ((trivialTorsorFunctor T1).obj Y.over).base.left = (R.obj pYC).base.left)
      (_ : (eY.hom.base).left = eqToHom hY)
      (xF : (a.mixed q).X.toSchPseudofunctor.obj ⟨op S0⟩)
      (_ : xF.snd.down.as = bpoint.left)
      (yX : ComplexPoint Y.over)
      (φx : (⟨S0, xF⟩ : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck) ⟶ pYC)
      (_ : φx.base = yX.left ≫ eqToHom hpbase.symm)
      (s : Over.mk (𝟙 S0) ⟶ E.obj (R.obj ⟨S0, xF⟩)),
      let hTrivBase : ((trivialTorsorFunctor T1).obj Y.over).base = Y.over :=
        Functor.congr_obj (trivialTorsorFunctor_forget T1) Y.over
      let sY : Y.over ⟶ E.obj (R.obj pYC) :=
        eqToHom hTrivBase.symm ≫ (trivialTorsorPointedFamily T1).sec Y.over ≫ E.map eY.hom
      (s ≫ E.map (R.map φx)) ≫ (R.obj pYC).fiber.π = (yX ≫ sY) ≫ (R.obj pYC).fiber.π := by
  intro Z P q c W R E pYC hpbase eY hY heY_base_left xF hxsnd yX φx hφx_base s hTrivBase sY
  let H := quotientSlice (T1).X (Over.mk (𝟙 S0))
  apply Over.OverMorphism.ext
  rw [Category.assoc, Category.assoc]
  have hL : (E.map (R.map φx) ≫ (R.obj pYC).fiber.π) =
      (R.obj ⟨S0, xF⟩).fiber.π ≫ (R.map φx).base :=
    torsorTotalSpace_map_π (R.map φx)
  have hR : sY ≫ (R.obj pYC).fiber.π = eqToHom hTrivBase.symm ≫ eY.hom.base := by
    dsimp only [sY]
    have hπ := torsorTotalSpace_map_π eY.hom
    change E.map eY.hom ≫ (R.obj pYC).fiber.π =
      ((trivialTorsorFunctor T1).obj Y.over).fiber.π ≫ eY.hom.base at hπ
    rw [Category.assoc, Category.assoc, hπ]
    have hsec : (trivialTorsorPointedFamily T1).sec Y.over ≫
        ((trivialTorsorFunctor T1).obj Y.over).fiber.π =
        𝟙 ((trivialTorsorFunctor T1).obj Y.over).base :=
      (trivialTorsorPointedFamily T1).sec_π Y.over
    rw [← Category.assoc ((trivialTorsorPointedFamily T1).sec Y.over), hsec, Category.id_comp]
  rw [hL, hR, ← Category.assoc]
  have hmark := (actionQuotientUnderlyingTestMarking T1 Z.stack Z.action).val.hom.naturality
    (c.map φx)
  have hmark_x := (actionQuotientUnderlyingTestMarking T1 Z.stack Z.action).property
    (c.obj ⟨S0, xF⟩)
  have hmark_y := (actionQuotientUnderlyingTestMarking T1 Z.stack Z.action).property
    (c.obj pYC)
  let hxL : (R.obj ⟨S0, xF⟩).base.left = S0 :=
    (congrArg Over.left (Functor.congr_obj P.2.property
      ((sliceExtensionTotalComparison P.1).obj (c.obj ⟨S0, xF⟩)))).trans
        (c.obj ⟨S0, xF⟩).fiber.2
  let hpL : (R.obj pYC).base.left = pYC.base :=
    (congrArg Over.left (Functor.congr_obj P.2.property
      ((sliceExtensionTotalComparison P.1).obj (c.obj pYC)))).trans (c.obj pYC).fiber.2
  have hRmap_left : (R.map φx).base.left =
      eqToHom hxL ≫ yX.left ≫ eqToHom (hpbase.symm.trans hpL.symm) := by
    change (totalProj H).map (R.map φx) ≫ _ = _ at hmark
    rw [hmark_x, hmark_y] at hmark
    have h' := congrArg (· ≫ eqToHom hpL.symm) hmark
    have h'' : (R.map φx).base.left = eqToHom hxL ≫ (c.map φx).base ≫ eqToHom hpL.symm := by
      simpa [Category.assoc] using h'
    have hφc : (c.map φx).base = φx.base := rfl
    rw [h'', hφc, hφx_base, Category.assoc, eqToHom_trans]
  have hterm : (s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ eqToHom hxL = 𝟙 S0 := by
    have hcomp_w : ((s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ (R.obj ⟨S0, xF⟩).base.hom) = 𝟙 S0 :=
      (s ≫ (R.obj ⟨S0, xF⟩).fiber.π).w
    have hstr_x : (c.obj ⟨S0, xF⟩).fiber.1.base = Over.mk (𝟙 S0) := by
      have hbe := SliceExtension.base_eq (c.obj ⟨S0, xF⟩).fiber
      have hg : SliceExtension.g (c.obj ⟨S0, xF⟩).fiber = 𝟙 S0 := by
        have h1 := StackOver.Hom.str_app (a.toQuotient q) S0 xF
        have hm_str : (a.mixed q).str xF = 𝟙 S0 := by
          have h2 := StackOver.Hom.str_app (StackOver.twoFibreProductSnd q a.classifying) S0 xF
          have h3 : (schemeOverStack a.pair.quotient).str xF.snd = bpoint.left ≫ a.pair.quotient.hom := by
            change xF.snd.down.as ≫ a.pair.quotient.hom = _
            rw [hxsnd]
          exact h2.symm.trans (h3.trans bpoint.w)
        exact h1.trans hm_str
      rw [hbe, hg]
    have hRx_base : (R.obj ⟨S0, xF⟩).base = Over.mk (𝟙 S0) :=
      (Functor.congr_obj P.2.property
        ((sliceExtensionTotalComparison P.1).obj (c.obj ⟨S0, xF⟩))).trans hstr_x
    have hOverMor : Over.homMk ((s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ eqToHom hxL)
        (by
          change ((s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ eqToHom hxL) ≫ 𝟙 S0 = 𝟙 S0
          rw [Category.comp_id]
          have h2 : (R.obj ⟨S0, xF⟩).base.hom = eqToHom hxL := by
            have h2' : ∀ {A : Over S0} (hA : A = Over.mk (𝟙 S0)),
                A.hom = eqToHom (congrArg Over.left hA) := by
              rintro _ rfl
              simp
            exact h2' hRx_base
          rw [← h2]
          exact hcomp_w) = (𝟙 (Over.mk (𝟙 S0)) : Over.mk (𝟙 S0) ⟶ Over.mk (𝟙 S0)) :=
      Over.mkIdTerminal.hom_ext _ _
    exact (congrArg Over.Hom.left hOverMor).trans (by rfl)
  change (s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ (R.map φx).base.left =
    yX.left ≫ (eqToHom hTrivBase.symm).left ≫ (eY.hom.base).left
  have hTrivLeft : (eqToHom hTrivBase.symm).left = eqToHom (congrArg Over.left hTrivBase.symm) :=
    CategoryTheory.eqToHom_map (Over.forget S0) hTrivBase.symm
  calc
    (s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ (R.map φx).base.left
        = ((s ≫ (R.obj ⟨S0, xF⟩).fiber.π).left ≫ eqToHom hxL) ≫
            yX.left ≫ eqToHom (hpbase.symm.trans hpL.symm) := by
          rw [hRmap_left, Category.assoc]
    _ = 𝟙 S0 ≫ yX.left ≫ eqToHom (hpbase.symm.trans hpL.symm) := by
          rw [hterm]
    _ = yX.left ≫ eqToHom (hpbase.symm.trans hpL.symm) := Category.id_comp _
    _ = yX.left ≫ (eqToHom (congrArg Over.left hTrivBase.symm) ≫ eqToHom hY) := by
          rw [eqToHom_trans]
    _ = yX.left ≫ (eqToHom hTrivBase.symm).left ≫ (eY.hom.base).left := by
          rw [hTrivLeft, heY_base_left]

/-- Any natural torsor map `ρ : R ⟶ const t` on the mixed quotient of a smooth projective
complex variety `Y` with torus action, lifting the same base morphism as `mixedCanonicalTorsorMap`,
differs from `mixedCanonicalTorsorMap` by a single constant element `g₀ : Spec ℂ ⟶ T₁` on every
point over a fixed point `bpoint` of the pair's quotient base (lifted to `u` in the torsor). -/
theorem mixed_torsor_map_const_on_proper_integral_fiber
    (Y : SmoothProjectiveComplexVariety) [ModObj (T1).X Y.over]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (bpoint : ComplexPoint a.pair.quotient)
    (u : ComplexPoint a.pair.torsorObject.E)
    (hu : u.left ≫ a.pair.torsorObject.π.left = bpoint.left)
    (rep : (schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over)) :
    let Z := schemeActionEquivariantChowStack T1 Y.over (𝟙 T1)
    let P := stackActionQuotientSlicePresentation T1 Z.stack Z.action
    let H := quotientSlice (T1).X (Over.mk (𝟙 S0))
    let q := stackActionQuotientForget T1 Z.stack Z.action
    let c := Pseudofunctor.CoGrothendieck.map (a.toQuotient q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace T1 ⋙ Mod.forget (D := Over S0) (T1).X
    ∀ (ρ : R ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
        (ρ.app x)) →
      letI : ModObj (T1).X a.pair.torsorObject.E := a.pair.torsorObject.act
      letI : MulAction (Over.mk (𝟙 S0) ⟶ (T1).X) (Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E) :=
        CategoryTheory.Hom.mulAction (Over.mk (𝟙 S0))
      ∃ g₀ : Over.mk (𝟙 S0) ⟶ (T1).X,
        ∀ (x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck)
          (hxbase : x.base = S0)
          (_ : x.fiber.snd.down.as = eqToHom hxbase ≫ bpoint.left)
          (s : Over.mk (𝟙 S0) ⟶ E.obj (R.obj x)),
          (show Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E from s ≫ E.map (ρ.app x)) =
            g₀ • (show Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E from
              s ≫ E.map ((mixedCanonicalTorsorMap a Z.stack Z.action).app x)) := by
  classical
  intro Z P H q c W R t E ρ htotal
  let _ : ModObj (T1).X a.pair.torsorObject.E := a.pair.torsorObject.act
  let _ : IsFppfGTorsor (G := (T1).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  let hT : IsSplitTorusOver T1 :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  have hcommT : IsCommMonObj (T1).X := hT.isCommMonObj
  have hAffT : IsAffine (T1).X.left := isAffine_of_isAffineHom (T1).X.hom
  let κ := mixedCanonicalTorsorMap a Z.stack Z.action
  -- 1. Extract the 2-Cartesian unit square for `[Y / T₁] ⟶ BT₁`.
  let OZ := StackOver.ofSlice Z.stack.val Z.stack.property.1 Z.stack.property.2
  obtain ⟨_, _, _, _, kZ, tZ, sqZ, htZ, _⟩ :=
    stackActionQuotient_unit_isTwoCartesian_marked T1 Z.stack Z.action
  obtain ⟨sq, hapex, hfst, hsnd⟩ := sqZ
  rcases sq with ⟨_, _, _, apex, fst, snd, comm, isEquiv⟩
  dsimp only at hapex hfst hsnd
  subst hapex
  have hfst' : fst = kZ := eq_of_heq hfst
  have hsnd' : snd = OZ.toBase := eq_of_heq hsnd
  subst hfst' hsnd'
  -- 2. Compare `bpoint ≫ a.classifying` with `tZ` via `torsor_classifyingMap_total_iso` at `u`.
  obtain ⟨Λ⟩ := torsor_classifyingMap_total_iso T1 a.pair.torsorObject
    a.classifying.left a.classifies tZ htZ
  have hu_π : (schemeStackMap u.left).vcomp (schemeStackMap a.pair.torsorObject.π.left) =
      schemeStackMap bpoint.left := by
    rw [← schemeStackMap_comp_eq, hu]
  have hu_hom : (schemeStackMap u.left).vcomp (schemeStackMap a.pair.torsorObject.E.hom) =
      Pseudofunctor.StrongTrans.id (schemeStack S0).toSchPseudofunctor := by
    rw [← schemeStackMap_comp_eq, u.w]
    exact schemeStackMap_id_eq
  let toB : OZ.X.toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor := OZ.toBase
  let qL : (stackActionQuotient T1 Z.stack Z.action).X.toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := q.left
  let cL : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := a.classifying.left
  let su : (schemeStack S0).toSchPseudofunctor ⟶
      (schemeStack a.pair.torsorObject.E.left).toSchPseudofunctor := schemeStackMap u.left
  let sπ : (schemeStack a.pair.torsorObject.E.left).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor :=
    schemeStackMap a.pair.torsorObject.π.left
  let sE : (schemeStack a.pair.torsorObject.E.left).toSchPseudofunctor ⟶
      (schemeStack S0).toSchPseudofunctor := schemeStackMap a.pair.torsorObject.E.hom
  let sb : (schemeStack S0).toSchPseudofunctor ⟶
      (schemeStack a.pair.quotient.left).toSchPseudofunctor := schemeStackMap bpoint.left
  let tZ' : (schemeStack S0).toSchPseudofunctor ⟶
      (quotientStackOver (T1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor := tZ
  let Λ' : sπ ≫ cL ≅ sE ≫ tZ' := Λ
  have hu_π' : sb = su ≫ sπ := hu_π.symm
  have hu_hom' : su ≫ sE = 𝟙 (schemeStack S0).toSchPseudofunctor := hu_hom
  let lamU : sb ≫ cL ≅ tZ' :=
    (eqToIso (congrArg (· ≫ cL) hu_π')) ≪≫
      (Bicategory.associator su sπ cL) ≪≫
      Bicategory.whiskerLeftIso su Λ' ≪≫
      (Bicategory.associator su sE tZ').symm ≪≫
      (eqToIso (congrArg (· ≫ tZ') hu_hom')) ≪≫ Bicategory.leftUnitor tZ'
  let θmix : fst ≫ qL ≅ (toB ≫ sb) ≫ cL :=
    comm ≪≫ Bicategory.whiskerLeftIso toB lamU.symm ≪≫
      (Bicategory.associator toB sb cL).symm
  let ψmix : OZ.X.toSchPseudofunctor ⟶ (a.mixed q).X.toSchPseudofunctor :=
    twoFibreProductLift.{0, 1} qL cL fst (toB ≫ sb) θmix
  let idY_fib : Z.stack.val.obj ⟨op Y.over⟩ :=
    (eqToHom (congrArg (fun (K : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
      K.obj ⟨op Y.over⟩) rep.symm)).toFunctor.obj ⟨⟨𝟙 Y.over⟩⟩
  let idY : OZ.X.toSchPseudofunctor.obj ⟨op Y.scheme⟩ := SliceExtension.mk Y.structureMap idY_fib
  let pYC : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map ψmix).obj ⟨Y.scheme, idY⟩
  -- 3. Trivialize `R.obj pYC` over `Y.over` and compare `ρ` and `κ` on its section `sY`.
  obtain ⟨eY, hY, heY_base_left⟩ := fiber_const_trivial_iso Y a rep tZ' htZ fst comm sb θmix
  let hTrivBase : ((trivialTorsorFunctor T1).obj Y.over).base = Y.over :=
    Functor.congr_obj (trivialTorsorFunctor_forget T1) Y.over
  let sY : Y.over ⟶ E.obj (R.obj pYC) :=
    eqToHom hTrivBase.symm ≫ (trivialTorsorPointedFamily T1).sec Y.over ≫ E.map eY.hom
  have hbase_eq : (ρ.app pYC).base = (κ.app pYC).base :=
    base_eq_of_totalProj_isHomLift _ (ρ.app pYC) (κ.app pYC) (htotal pYC)
      (mixedCanonicalTorsorMap_isHomLift a Z.stack Z.action pYC)
  have hsY_proj :
      (sY ≫ E.map (κ.app pYC)) ≫ a.pair.torsorObject.π =
        (sY ≫ E.map (ρ.app pYC)) ≫ a.pair.torsorObject.π := by
    have hκ : E.map (κ.app pYC) ≫ a.pair.torsorObject.π = (R.obj pYC).fiber.π ≫ (κ.app pYC).base :=
      torsorTotalSpace_map_π (κ.app pYC)
    have hρ : E.map (ρ.app pYC) ≫ a.pair.torsorObject.π = (R.obj pYC).fiber.π ≫ (ρ.app pYC).base :=
      torsorTotalSpace_map_π (ρ.app pYC)
    calc
      (sY ≫ E.map (κ.app pYC)) ≫ a.pair.torsorObject.π
          = sY ≫ E.map (κ.app pYC) ≫ a.pair.torsorObject.π := Category.assoc _ _ _
      _ = sY ≫ (R.obj pYC).fiber.π ≫ (κ.app pYC).base := congrArg (sY ≫ ·) hκ
      _ = sY ≫ (R.obj pYC).fiber.π ≫ (ρ.app pYC).base :=
            congrArg (fun φ => sY ≫ (R.obj pYC).fiber.π ≫ φ) hbase_eq.symm
      _ = sY ≫ E.map (ρ.app pYC) ≫ a.pair.torsorObject.π := congrArg (sY ≫ ·) hρ.symm
      _ = (sY ≫ E.map (ρ.app pYC)) ≫ a.pair.torsorObject.π := (Category.assoc _ _ _).symm
  obtain ⟨gY, hgY, -⟩ :=
    IsFppfGTorsor.existsUnique_smul_eq (G := (T1).X) a.pair.torsorObject.π
      (sY ≫ E.map (κ.app pYC)) (sY ≫ E.map (ρ.app pYC)) hsY_proj
  let _ : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  let _ : IsProper Y.structureMap := inferInstance
  let _ : Group (Over.mk (𝟙 S0) ⟶ (T1).X) := CategoryTheory.Hom.group
  let g₀ : Over.mk (𝟙 S0) ⟶ (T1).X :=
    if hne : Nonempty (ComplexPoint Y.over) then hne.some ≫ gY else 1
  have hg₀ : ∀ y : ComplexPoint Y.over, y ≫ gY = g₀ := by
    intro y
    have hne : Nonempty (ComplexPoint Y.over) := ⟨y⟩
    dsimp only [g₀]
    rw [dite_eq_left hne]
    apply Over.OverMorphism.ext
    exact proper_integral_hom_to_affine_const Y.structureMap gY.left y.left hne.some.left y.w hne.some.w
  refine ⟨g₀, ?_⟩
  -- 4. For any `x` over `S0` with second component `bpoint`, map `x ⟶ pYC` and conclude.
  intro x hxbase hxsnd s
  rcases x with ⟨xB, xF⟩
  dsimp only at hxbase hxsnd
  subst hxbase
  rw [eqToHom_refl, Category.id_comp] at hxsnd
  obtain ⟨yX, φx, hφx_base⟩ :=
    fiber_const_point_mor_exists Y a bpoint rep tZ' fst comm isEquiv lamU xF hxsnd
  let eS : Over.mk (𝟙 S0) ⟶ E.obj (R.obj pYC) := s ≫ E.map (R.map φx)
  let eYpt : Over.mk (𝟙 S0) ⟶ E.obj (R.obj pYC) := yX ≫ sY
  have heS_eq_eYpt_proj : eS ≫ (R.obj pYC).fiber.π = eYpt ≫ (R.obj pYC).fiber.π :=
    fiber_const_proj_eq Y a bpoint pYC rfl eY hY heY_base_left xF hxsnd yX φx
      (by simpa [Category.comp_id] using hφx_base) s
  let _ : ModObj (T1).X (R.obj pYC).fiber.E := (R.obj pYC).fiber.act
  let _ : IsFppfGTorsor (G := (T1).X) (R.obj pYC).fiber.π := (R.obj pYC).fiber.isTorsor
  obtain ⟨h, hh, -⟩ :=
    IsFppfGTorsor.existsUnique_smul_eq (G := (T1).X) (R.obj pYC).fiber.π eYpt eS
      heS_eq_eYpt_proj.symm
  let _ : ModObj (T1).X (E.obj (R.obj pYC)) := (R.obj pYC).fiber.act
  let _ : ModObj (T1).X (E.obj (R.obj ⟨S0, xF⟩)) := (R.obj ⟨S0, xF⟩).fiber.act
  let pρ : E.obj (R.obj pYC) ⟶ a.pair.torsorObject.E := E.map (ρ.app pYC)
  let pκ : E.obj (R.obj pYC) ⟶ a.pair.torsorObject.E := E.map (κ.app pYC)
  let rρ : E.obj (R.obj ⟨S0, xF⟩) ⟶ a.pair.torsorObject.E := E.map (ρ.app ⟨S0, xF⟩)
  let rκ : E.obj (R.obj ⟨S0, xF⟩) ⟶ a.pair.torsorObject.E := E.map (κ.app ⟨S0, xF⟩)
  have hnatρ : E.map (R.map φx) ≫ pρ = rρ := map_comp_eq_of_nat_const R E ρ φx
  have hnatκ : E.map (R.map φx) ≫ pκ = rκ := map_comp_eq_of_nat_const R E κ φx
  have : IsModHom (T1).X pρ := ((torsorTotalSpace T1).map (ρ.app pYC)).isModHom
  have : IsModHom (T1).X pκ := ((torsorTotalSpace T1).map (κ.app pYC)).isModHom
  let fρ : Y.over ⟶ a.pair.torsorObject.E := sY ≫ pρ
  let fκ : Y.over ⟶ a.pair.torsorObject.E := sY ≫ pκ
  have heYpt_eq : (show Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E from eYpt ≫ pρ) =
      g₀ • (show Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E from eYpt ≫ pκ) := by
    calc
      (show Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E from eYpt ≫ pρ)
          = yX ≫ fρ := Category.assoc yX sY pρ
      _ = yX ≫ (gY • fκ) := congrArg (yX ≫ ·) hgY.symm
      _ = (yX ≫ gY) • (yX ≫ fκ) := comp_smul_hom yX gY fκ
      _ = g₀ • (eYpt ≫ pκ) := by
            rw [hg₀ yX]
            exact congrArg (g₀ • ·) (Category.assoc yX sY pκ).symm
  exact fiber_const_finish (G := (T1).X) hnatρ hnatκ hh heYpt_eq

end HodgeAtoms.Stack
