module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule.api
import Mathlib.Algebra.TrivSqZeroExt.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
  CartesianMonoidalCategory Functor.LaxMonoidal Opposite PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Symmetric `Rᵐᵒᵖ`-module structure on an `R`-module for a commutative ring `R`. -/
@[instance_reducible]
private def symmOpModule (R M : Type w) [CommRing R] [AddCommGroup M] [Module R M] :
    Module Rᵐᵒᵖ M where
  smul r m := r.unop • m
  one_smul := one_smul R
  mul_smul r s m := by
    change (s.unop * r.unop) • m = r.unop • (s.unop • m)
    rw [mul_comm, mul_smul]
  smul_zero r := smul_zero r.unop
  smul_add r m n := smul_add r.unop m n
  add_smul r s m := add_smul r.unop s.unop m
  zero_smul := zero_smul R

/-- Commutative ring structure on `TrivSqZeroExt R M` via the symmetric `Rᵐᵒᵖ`-action. -/
@[instance_reducible]
private def trivSqZeroExtCommRing (R M : Type w) [CommRing R] [AddCommGroup M] [Module R M] :
    CommRing (TrivSqZeroExt R M) :=
  letI : Module Rᵐᵒᵖ M := symmOpModule R M
  letI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  inferInstance

private theorem trivSqZeroExt_fst_inl_add_inr {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (m : M) :
    (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m : TrivSqZeroExt R M).fst = r := by
  simp [TrivSqZeroExt.fst_add]

private theorem trivSqZeroExt_snd_inl_add_inr {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (m : M) :
    (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m : TrivSqZeroExt R M).snd = m := by
  simp [TrivSqZeroExt.snd_add]

private theorem trivSqZeroExt_inl_fst_add_inr_snd {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (x : TrivSqZeroExt R M) :
    (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd : TrivSqZeroExt R M) = x := by
  apply TrivSqZeroExt.ext
  · exact trivSqZeroExt_fst_inl_add_inr x.fst x.snd
  · exact trivSqZeroExt_snd_inl_add_inr x.fst x.snd

private theorem trivSqZeroExt_add_inl_add_inr {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (r₁ r₂ : R) (m₁ m₂ : M) :
    (TrivSqZeroExt.inl r₁ + TrivSqZeroExt.inr m₁ : TrivSqZeroExt R M) +
      (TrivSqZeroExt.inl r₂ + TrivSqZeroExt.inr m₂) =
    TrivSqZeroExt.inl (r₁ + r₂) + TrivSqZeroExt.inr (m₁ + m₂) := by
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

private theorem trivSqZeroExt_mul_inl_add_inr {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (r₁ r₂ : R) (m₁ m₂ : M) :
    letI : CommRing (TrivSqZeroExt R M) := trivSqZeroExtCommRing R M
    (TrivSqZeroExt.inl r₁ + TrivSqZeroExt.inr m₁) *
      (TrivSqZeroExt.inl r₂ + TrivSqZeroExt.inr m₂) =
    TrivSqZeroExt.inl (r₁ * r₂) + TrivSqZeroExt.inr (r₁ • m₂ + r₂ • m₁) := by
  let _ : Module Rᵐᵒᵖ M := symmOpModule R M
  let _ : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  apply TrivSqZeroExt.ext
  · change ((TrivSqZeroExt.inl r₁ + TrivSqZeroExt.inr m₁ : TrivSqZeroExt R M).fst *
      (TrivSqZeroExt.inl r₂ + TrivSqZeroExt.inr m₂ : TrivSqZeroExt R M).fst) =
      (TrivSqZeroExt.inl (r₁ * r₂) + TrivSqZeroExt.inr (r₁ • m₂ + r₂ • m₁) : TrivSqZeroExt R M).fst
    simp only [trivSqZeroExt_fst_inl_add_inr]
  · rw [TrivSqZeroExt.snd_mul, trivSqZeroExt_fst_inl_add_inr, trivSqZeroExt_fst_inl_add_inr,
      trivSqZeroExt_snd_inl_add_inr, trivSqZeroExt_snd_inl_add_inr, trivSqZeroExt_snd_inl_add_inr]
    rfl

private theorem trivSqZeroExt_snd_mul_symm {R M : Type w} [CommRing R] [AddCommGroup M]
    [Module R M] (x y : TrivSqZeroExt R M) :
    letI : CommRing (TrivSqZeroExt R M) := trivSqZeroExtCommRing R M
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := by
  let _ : Module Rᵐᵒᵖ M := symmOpModule R M
  let _ : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  exact TrivSqZeroExt.snd_mul x y

/-- The underlying presheaf of commutative rings of the trivial square-zero extension `B ⊕ L`. -/
private def trivSqZeroExtPresheaf {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) (L : SheafOfModules.{w} (ringCatSheaf B)) :
    Dᵒᵖ ⥤ CommRingCat.{w} where
  obj U :=
    @CommRingCat.of (TrivSqZeroExt (B.obj.obj U) (L.val.obj U))
      (trivSqZeroExtCommRing (B.obj.obj U) (L.val.obj U))
  map {U V} f :=
    letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L.val.obj U)) :=
      trivSqZeroExtCommRing (B.obj.obj U) (L.val.obj U)
    letI : CommRing (TrivSqZeroExt (B.obj.obj V) (L.val.obj V)) :=
      trivSqZeroExtCommRing (B.obj.obj V) (L.val.obj V)
    CommRingCat.ofHom
      { toFun x := TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
          TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f x.snd))
        map_one' := by
          apply TrivSqZeroExt.ext
          · rw [trivSqZeroExt_fst_inl_add_inr]; exact map_one (B.obj.map f).hom
          · rw [trivSqZeroExt_snd_inl_add_inr]; exact map_zero (L.val.map f).hom
        map_mul' x y := by
          refine Eq.trans ?_ (trivSqZeroExt_mul_inl_add_inr ((B.obj.map f).hom x.fst)
            ((B.obj.map f).hom y.fst) (id (α := L.val.obj V) (L.val.map f x.snd))
            (id (α := L.val.obj V) (L.val.map f y.snd))).symm
          apply TrivSqZeroExt.ext
          · rw [trivSqZeroExt_fst_inl_add_inr, trivSqZeroExt_fst_inl_add_inr]
            change (B.obj.map f).hom (x.fst * y.fst) = _
            exact map_mul (B.obj.map f).hom x.fst y.fst
          · rw [trivSqZeroExt_snd_inl_add_inr, trivSqZeroExt_snd_inl_add_inr]
            have hsm := trivSqZeroExt_snd_mul_symm x y
            change L.val.map f (x * y).snd =
              (B.obj.map f).hom x.fst • (L.val.map f y.snd : L.val.obj V) +
              (B.obj.map f).hom y.fst • (L.val.map f x.snd : L.val.obj V)
            rw [hsm, map_add (L.val.map f).hom, L.val.map_smul, L.val.map_smul]
            rfl
        map_zero' := by
          apply TrivSqZeroExt.ext
          · rw [trivSqZeroExt_fst_inl_add_inr]; exact map_zero (B.obj.map f).hom
          · rw [trivSqZeroExt_snd_inl_add_inr]; exact map_zero (L.val.map f).hom
        map_add' x y := by
          refine Eq.trans ?_ (trivSqZeroExt_add_inl_add_inr ((B.obj.map f).hom x.fst)
            ((B.obj.map f).hom y.fst) (id (α := L.val.obj V) (L.val.map f x.snd))
            (id (α := L.val.obj V) (L.val.map f y.snd))).symm
          apply TrivSqZeroExt.ext
          · rw [trivSqZeroExt_fst_inl_add_inr, trivSqZeroExt_fst_inl_add_inr]
            exact map_add (B.obj.map f).hom x.fst y.fst
          · rw [trivSqZeroExt_snd_inl_add_inr, trivSqZeroExt_snd_inl_add_inr]
            exact map_add (L.val.map f).hom x.snd y.snd }
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · change (TrivSqZeroExt.inl ((B.obj.map (𝟙 U)).hom x.fst) +
        TrivSqZeroExt.inr (id (α := L.val.obj U) (L.val.map (𝟙 U) x.snd))).fst = x.fst
      rw [trivSqZeroExt_fst_inl_add_inr, B.obj.map_id]; rfl
    · change (TrivSqZeroExt.inl ((B.obj.map (𝟙 U)).hom x.fst) +
        TrivSqZeroExt.inr (id (α := L.val.obj U) (L.val.map (𝟙 U) x.snd))).snd = x.snd
      rw [trivSqZeroExt_snd_inl_add_inr]
      change L.val.map (𝟙 U) x.snd = x.snd
      rw [L.val.map_id]; rfl
  map_comp {U V W} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · change (TrivSqZeroExt.inl ((B.obj.map (f ≫ g)).hom x.fst) +
          TrivSqZeroExt.inr (id (α := L.val.obj W) (L.val.map (f ≫ g) x.snd))).fst =
        (TrivSqZeroExt.inl ((B.obj.map g).hom (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
            TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f x.snd))).fst) +
          TrivSqZeroExt.inr (id (α := L.val.obj W) (L.val.map g
            (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f x.snd))).snd))).fst
      rw [trivSqZeroExt_fst_inl_add_inr, trivSqZeroExt_fst_inl_add_inr,
        trivSqZeroExt_fst_inl_add_inr, B.obj.map_comp]; rfl
    · change (TrivSqZeroExt.inl ((B.obj.map (f ≫ g)).hom x.fst) +
          TrivSqZeroExt.inr (id (α := L.val.obj W) (L.val.map (f ≫ g) x.snd))).snd =
        (TrivSqZeroExt.inl ((B.obj.map g).hom (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
            TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f x.snd))).fst) +
          TrivSqZeroExt.inr (id (α := L.val.obj W) (L.val.map g
            (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f x.snd))).snd))).snd
      rw [trivSqZeroExt_snd_inl_add_inr, trivSqZeroExt_snd_inl_add_inr,
        trivSqZeroExt_snd_inl_add_inr]
      change L.val.map (f ≫ g) x.snd = L.val.map g (L.val.map f x.snd)
      rw [L.val.map_comp]; rfl

private theorem trivSqZeroExtPresheaf_isSheaf {D : Type w} [Category.{w} D]
    {K : GrothendieckTopology D} [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) (L : SheafOfModules.{w} (ringCatSheaf B)) :
    Presheaf.IsSheaf K (trivSqZeroExtPresheaf B L) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget K (trivSqZeroExtPresheaf B L) (forget CommRingCat.{w})]
  let SB := (sheafCompose K (forget CommRingCat.{w})).obj B
  let XL := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj L
  let e : (trivSqZeroExtPresheaf B L ⋙ forget CommRingCat.{w}) ≅ (SB ⊗ XL).obj :=
    NatIso.ofComponents (fun U =>
      { hom := TypeCat.ofHom fun x : TrivSqZeroExt (B.obj.obj U) (L.val.obj U) => (x.fst, x.snd)
        inv := TypeCat.ofHom fun p : B.obj.obj U × L.val.obj U =>
          (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 :
            TrivSqZeroExt (B.obj.obj U) (L.val.obj U))
        hom_inv_id := by
          ext x
          exact trivSqZeroExt_inl_fst_add_inr_snd x
        inv_hom_id := by
          ext p
          let r : B.obj.obj U := p.1
          let m : L.val.obj U := p.2
          exact Prod.ext (trivSqZeroExt_fst_inl_add_inr r m)
            (trivSqZeroExt_snd_inl_add_inr r m) })
      (fun {U V} f => by
        ext x
        exact Prod.ext
          (trivSqZeroExt_fst_inl_add_inr ((B.obj.map f).hom x.fst)
            (id (α := L.val.obj V) (L.val.map f x.snd)))
          (trivSqZeroExt_snd_inl_add_inr ((B.obj.map f).hom x.fst)
            (id (α := L.val.obj V) (L.val.map f x.snd))))
  exact (Presheaf.isSheaf_of_iso_iff e.symm).mp (SB ⊗ XL).property

/-- The trivial square-zero extension `B ⊕ L` of a sheaf of commutative rings `B` by a sheaf of
`B`-modules `L`, as a sheaf of commutative rings. -/
private def trivSqZeroExtSheaf {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) (L : SheafOfModules.{w} (ringCatSheaf B)) :
    Sheaf K CommRingCat.{w} :=
  ⟨trivSqZeroExtPresheaf B L, trivSqZeroExtPresheaf_isSheaf B L⟩

private def trivSqZeroExtSheaf_fst {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) (L : SheafOfModules.{w} (ringCatSheaf B)) :
    trivSqZeroExtSheaf B L ⟶ B :=
  ⟨{ app U :=
      letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L.val.obj U)) :=
        trivSqZeroExtCommRing (B.obj.obj U) (L.val.obj U)
      CommRingCat.ofHom
        { toFun x := x.fst
          map_one' := rfl
          map_mul' _ _ := rfl
          map_zero' := rfl
          map_add' _ _ := rfl }
     naturality {U V} f := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact trivSqZeroExt_fst_inl_add_inr ((B.obj.map f).hom x.fst)
        (id (α := L.val.obj V) (L.val.map f x.snd)) }⟩

private def trivSqZeroExtSheaf_inl {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) (L : SheafOfModules.{w} (ringCatSheaf B)) :
    B ⟶ trivSqZeroExtSheaf B L :=
  ⟨{ app U :=
      letI : Module (B.obj.obj U)ᵐᵒᵖ (L.val.obj U) := symmOpModule (B.obj.obj U) (L.val.obj U)
      letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L.val.obj U)) :=
        trivSqZeroExtCommRing (B.obj.obj U) (L.val.obj U)
      CommRingCat.ofHom
        { toFun r := TrivSqZeroExt.inl r
          map_one' := rfl
          map_mul' a b := by
            apply TrivSqZeroExt.ext
            · rfl
            · rw [trivSqZeroExt_snd_mul_symm]; simp
          map_zero' := rfl
          map_add' _ _ := by apply TrivSqZeroExt.ext <;> simp }
     naturality {U V} f := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      apply TrivSqZeroExt.ext
      · exact (trivSqZeroExt_fst_inl_add_inr ((B.obj.map f).hom r)
          (id (α := L.val.obj V) (L.val.map f 0))).symm
      · change (0 : L.val.obj V) = (TrivSqZeroExt.inl ((B.obj.map f).hom r) +
          TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f 0))).snd
        rw [trivSqZeroExt_snd_inl_add_inr]
        exact (map_zero (L.val.map f).hom).symm }⟩

private def trivSqZeroExtSheaf_map {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (B : Sheaf K CommRingCat.{w}) {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)}
    (g : L₁ ⟶ L₂) :
    trivSqZeroExtSheaf B L₁ ⟶ trivSqZeroExtSheaf B L₂ :=
  ⟨{ app U :=
      letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L₁.val.obj U)) :=
        trivSqZeroExtCommRing (B.obj.obj U) (L₁.val.obj U)
      letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L₂.val.obj U)) :=
        trivSqZeroExtCommRing (B.obj.obj U) (L₂.val.obj U)
      CommRingCat.ofHom
        { toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (g.val.app U x.snd)
          map_one' := by
            apply TrivSqZeroExt.ext
            · exact trivSqZeroExt_fst_inl_add_inr (1 : B.obj.obj U) (g.val.app U 0)
            · rw [trivSqZeroExt_snd_inl_add_inr]; exact map_zero (g.val.app U).hom
          map_mul' x y := by
            refine Eq.trans ?_ (trivSqZeroExt_mul_inl_add_inr x.fst y.fst
              (g.val.app U x.snd) (g.val.app U y.snd)).symm
            apply TrivSqZeroExt.ext
            · simp only [trivSqZeroExt_fst_inl_add_inr]; rfl
            · simp only [trivSqZeroExt_snd_inl_add_inr]
              have hsm := trivSqZeroExt_snd_mul_symm x y
              change g.val.app U (x * y).snd = _
              rw [hsm, map_add (g.val.app U).hom, LinearMap.map_smul, LinearMap.map_smul]
          map_zero' := by
            apply TrivSqZeroExt.ext
            · exact trivSqZeroExt_fst_inl_add_inr (0 : B.obj.obj U) (g.val.app U 0)
            · rw [trivSqZeroExt_snd_inl_add_inr]; exact map_zero (g.val.app U).hom
          map_add' x y := by
            refine Eq.trans ?_ (trivSqZeroExt_add_inl_add_inr x.fst y.fst
              (g.val.app U x.snd) (g.val.app U y.snd)).symm
            apply TrivSqZeroExt.ext
            · simp only [trivSqZeroExt_fst_inl_add_inr]; rfl
            · simp only [trivSqZeroExt_snd_inl_add_inr]
              exact map_add (g.val.app U).hom x.snd y.snd }
     naturality {U V} f := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      apply TrivSqZeroExt.ext
      · change (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj V) (L₁.val.map f x.snd))).fst) +
            TrivSqZeroExt.inr (g.val.app V (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj V) (L₁.val.map f x.snd))).snd)).fst =
          (TrivSqZeroExt.inl ((B.obj.map f).hom (TrivSqZeroExt.inl x.fst +
              TrivSqZeroExt.inr (g.val.app U x.snd)).fst) +
            TrivSqZeroExt.inr (id (α := L₂.val.obj V) (L₂.val.map f (TrivSqZeroExt.inl x.fst +
              TrivSqZeroExt.inr (g.val.app U x.snd)).snd))).fst
        simp only [trivSqZeroExt_fst_inl_add_inr]
      · change (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj V) (L₁.val.map f x.snd))).fst) +
            TrivSqZeroExt.inr (g.val.app V (TrivSqZeroExt.inl ((B.obj.map f).hom x.fst) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj V) (L₁.val.map f x.snd))).snd)).snd =
          (TrivSqZeroExt.inl ((B.obj.map f).hom (TrivSqZeroExt.inl x.fst +
              TrivSqZeroExt.inr (g.val.app U x.snd)).fst) +
            TrivSqZeroExt.inr (id (α := L₂.val.obj V) (L₂.val.map f (TrivSqZeroExt.inl x.fst +
              TrivSqZeroExt.inr (g.val.app U x.snd)).snd))).snd
        simp only [trivSqZeroExt_snd_inl_add_inr]
        exact PresheafOfModules.naturality_apply g.val f x.snd }⟩

/-- Relative derivations into a `B`-module sheaf restricted along `r : S ⟶ B` correspond
bijectively to commutative-ring sheaf maps `S ⟶ B ⊕ L` lifting `r` and trivial on `β : A' ⟶ S`. -/
private def derivationEquivTrivSqZeroExt
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {A' S B : Sheaf K CommRingCat.{w}} (β : A' ⟶ S) (r : S ⟶ B)
    (L : SheafOfModules.{w} (ringCatSheaf B)) :
    let N := (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (R := (ringCatSheaf B).obj)
      (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).obj L.val
    Derivation' N β.hom ≃
      { h : S ⟶ trivSqZeroExtSheaf B L //
        h ≫ trivSqZeroExtSheaf_fst B L = r ∧
        β ≫ h = β ≫ r ≫ trivSqZeroExtSheaf_inl B L } where
  toFun D :=
    let h : S ⟶ trivSqZeroExtSheaf B L :=
      ⟨{ app U :=
          letI : CommRing (TrivSqZeroExt (B.obj.obj U) (L.val.obj U)) :=
            trivSqZeroExtCommRing (B.obj.obj U) (L.val.obj U)
          CommRingCat.ofHom
            { toFun x := TrivSqZeroExt.inl ((r.hom.app U).hom x) +
                TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d x))
              map_one' := by
                apply TrivSqZeroExt.ext
                · rw [trivSqZeroExt_fst_inl_add_inr]; exact map_one (r.hom.app U).hom
                · rw [trivSqZeroExt_snd_inl_add_inr]; exact D.d_one U
              map_mul' x y := by
                refine Eq.trans ?_ (trivSqZeroExt_mul_inl_add_inr ((r.hom.app U).hom x)
                  ((r.hom.app U).hom y) (id (α := L.val.obj U) (D.d x))
                  (id (α := L.val.obj U) (D.d y))).symm
                apply TrivSqZeroExt.ext
                · simp only [trivSqZeroExt_fst_inl_add_inr]; exact map_mul (r.hom.app U).hom x y
                · simp only [trivSqZeroExt_snd_inl_add_inr]; exact D.d_mul x y
              map_zero' := by
                apply TrivSqZeroExt.ext
                · rw [trivSqZeroExt_fst_inl_add_inr]; exact map_zero (r.hom.app U).hom
                · rw [trivSqZeroExt_snd_inl_add_inr]; exact map_zero D.d
              map_add' x y := by
                refine Eq.trans ?_ (trivSqZeroExt_add_inl_add_inr ((r.hom.app U).hom x)
                  ((r.hom.app U).hom y) (id (α := L.val.obj U) (D.d x))
                  (id (α := L.val.obj U) (D.d y))).symm
                apply TrivSqZeroExt.ext
                · simp only [trivSqZeroExt_fst_inl_add_inr]; exact map_add (r.hom.app U).hom x y
                · simp only [trivSqZeroExt_snd_inl_add_inr]; exact map_add D.d x y }
         naturality {U V} f := by
          apply CommRingCat.hom_ext
          apply RingHom.ext
          intro x
          apply TrivSqZeroExt.ext
          · change (TrivSqZeroExt.inl ((r.hom.app V).hom ((S.obj.map f).hom x)) +
                TrivSqZeroExt.inr (id (α := L.val.obj V) (D.d ((S.obj.map f).hom x)))).fst =
              (TrivSqZeroExt.inl ((B.obj.map f).hom (TrivSqZeroExt.inl ((r.hom.app U).hom x) +
                  TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d x))).fst) +
                TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f
                  (TrivSqZeroExt.inl ((r.hom.app U).hom x) +
                    TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d x))).snd))).fst
            simp only [trivSqZeroExt_fst_inl_add_inr]
            have hnat := ConcreteCategory.congr_hom (r.hom.naturality f) x
            simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
            exact hnat
          · change (TrivSqZeroExt.inl ((r.hom.app V).hom ((S.obj.map f).hom x)) +
                TrivSqZeroExt.inr (id (α := L.val.obj V) (D.d ((S.obj.map f).hom x)))).snd =
              (TrivSqZeroExt.inl ((B.obj.map f).hom (TrivSqZeroExt.inl ((r.hom.app U).hom x) +
                  TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d x))).fst) +
                TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map f
                  (TrivSqZeroExt.inl ((r.hom.app U).hom x) +
                    TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d x))).snd))).snd
            simp only [trivSqZeroExt_snd_inl_add_inr]
            exact D.d_map f x }⟩
    ⟨h, by
      apply Sheaf.hom_ext
      ext U x
      exact trivSqZeroExt_fst_inl_add_inr ((r.hom.app U).hom x) (id (α := L.val.obj U) (D.d x)), by
      apply Sheaf.hom_ext
      ext U a
      apply TrivSqZeroExt.ext
      · exact trivSqZeroExt_fst_inl_add_inr ((r.hom.app U).hom ((β.hom.app U).hom a))
          (id (α := L.val.obj U) (D.d ((β.hom.app U).hom a)))
      · change (TrivSqZeroExt.inl ((r.hom.app U).hom ((β.hom.app U).hom a)) +
          TrivSqZeroExt.inr (id (α := L.val.obj U) (D.d ((β.hom.app U).hom a)))).snd = 0
        rw [trivSqZeroExt_snd_inl_add_inr]
        exact D.d_app a⟩
  invFun h :=
    { d {U} :=
        { toFun x := ((h.1.hom.app U).hom x).snd
          map_zero' := by
            have hm := map_zero (h.1.hom.app U).hom
            exact congrArg TrivSqZeroExt.snd hm
          map_add' x y := by
            have hm := map_add (h.1.hom.app U).hom x y
            exact congrArg TrivSqZeroExt.snd hm }
      d_mul {U} x y := by
        have hm := map_mul (h.1.hom.app U).hom x y
        have hfst : ∀ z : S.obj.obj U, ((h.1.hom.app U).hom z).fst = (r.hom.app U).hom z := fun z =>
          congrArg (fun m : S ⟶ B => (m.hom.app U).hom z) h.2.1
        let a : TrivSqZeroExt (B.obj.obj U) (L.val.obj U) := (h.1.hom.app U).hom x
        let b : TrivSqZeroExt (B.obj.obj U) (L.val.obj U) := (h.1.hom.app U).hom y
        have hsnd : ((h.1.hom.app U).hom (x * y)).snd =
            a.fst • b.snd + b.fst • a.snd :=
          (congrArg TrivSqZeroExt.snd hm).trans (trivSqZeroExt_snd_mul_symm a b)
        change ((h.1.hom.app U).hom (x * y)).snd = (r.hom.app U).hom x • b.snd + (r.hom.app U).hom y • a.snd
        rw [← hfst x, ← hfst y]
        exact hsnd
      d_app {U} a := by
        have hβ := congrArg (fun m : A' ⟶ trivSqZeroExtSheaf B L =>
          ((m.hom.app U).hom a).snd) h.2.2
        exact hβ
      d_map {U V} f x := by
        have hnat := congrArg TrivSqZeroExt.snd
          (ConcreteCategory.congr_hom (h.1.hom.naturality f) x)
        change ((h.1.hom.app V).hom ((S.obj.map f).hom x)).snd =
          (TrivSqZeroExt.inl ((B.obj.map f).hom ((h.1.hom.app U).hom x).fst) +
            TrivSqZeroExt.inr (id (α := L.val.obj V)
              (L.val.map f ((h.1.hom.app U).hom x).snd))).snd at hnat
        rw [trivSqZeroExt_snd_inl_add_inr] at hnat
        exact hnat }
  left_inv D := by
    ext U x
    exact trivSqZeroExt_snd_inl_add_inr ((r.hom.app U).hom x) (id (α := L.val.obj U) (D.d x))
  right_inv h := by
    apply Subtype.ext
    apply Sheaf.hom_ext
    ext U x
    have hfst : ((h.1.hom.app U).hom x).fst = (r.hom.app U).hom x :=
      congrArg (fun m : S ⟶ B => (m.hom.app U).hom x) h.2.1
    apply TrivSqZeroExt.ext
    · exact (trivSqZeroExt_fst_inl_add_inr ((r.hom.app U).hom x) ((h.1.hom.app U).hom x).snd).trans
        hfst.symm
    · exact trivSqZeroExt_snd_inl_add_inr ((r.hom.app U).hom x) ((h.1.hom.app U).hom x).snd

/-- Transporting derivations across the identification of `(moduleDirectImage d).obj L` with
`PresheafOfModules.pushforward` of `moduleDirectImageOverDirectImageRing d L`. -/
private theorem moduleDirectImageDerivationEquiv_exists
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (α : A ⟶ R) (d : RingedToposMorphism R B)
    (L : SheafOfModules.{w} (ringCatSheaf B)) :
    let rAdj := (RingedToposMorphism.ringedInverseDirectAdjunction d.geometric).homEquiv
      R B d.structureMap
    ∃ e : Derivation' ((Sheaf.moduleDirectImage d).obj L).val α.hom ≃
        Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
          (R := (ringCatSheaf ((ringedDirectImage d.geometric).obj B)).obj)
          (Functor.whiskerRight rAdj.hom (forget₂ CommRingCat RingCat.{w}))).obj
            (moduleDirectImageOverDirectImageRing d L).val) α.hom,
      ∀ (D : Derivation' ((Sheaf.moduleDirectImage d).obj L).val α.hom)
        (U : Cᵒᵖ) (x : R.obj.obj U),
        HEq ((e D).d x) (D.d x) := by
  intro rAdj
  have hobj : (Sheaf.moduleDirectImage d).obj L =
      (SheafOfModules.restrictScalars (moduleDirectImageRingMap d)).obj
        (moduleDirectImageOverDirectImageRing d L) :=
    Sheaf.moduleDirectImage_obj d L
  have hring : moduleDirectImageRingMap d =
      (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map rAdj :=
    Sheaf.moduleDirectImageRingMap_def d
  rw [hobj, hring]
  refine ⟨{ toFun D :=
              { d {U} := D.d
                d_mul {U} a b := D.d_mul a b
                d_map {U V} f x := D.d_map f x
                d_app {U} a := D.d_app a }
            invFun D :=
              { d {U} := D.d
                d_mul {U} a b := D.d_mul a b
                d_map {U V} f x := D.d_map f x
                d_app {U} a := D.d_app a }
            left_inv _ := rfl
            right_inv _ := rfl }, fun _ _ _ => HEq.rfl⟩

/-- Lift an isomorphism of underlying set-valued sheaves between two sheaves of commutative rings
that preserves `1`, `+`, and `*` to an isomorphism of sheaves of commutative rings. -/
private def ringSheafIsoOfSetIso {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (A B : Sheaf J CommRingCat.{w})
    (e : (sheafCompose J (forget CommRingCat.{w})).obj A ≅
         (sheafCompose J (forget CommRingCat.{w})).obj B)
    (hOne : ∀ U, let val : A.obj.obj U → B.obj.obj U := fun x => e.hom.hom.app U x; val 1 = 1)
    (hAdd : ∀ U (x y : A.obj.obj U),
      let val : A.obj.obj U → B.obj.obj U := fun z => e.hom.hom.app U z;
      val (x + y) = val x + val y)
    (hMul : ∀ U (x y : A.obj.obj U),
      let val : A.obj.obj U → B.obj.obj U := fun z => e.hom.hom.app U z;
      val (x * y) = val x * val y) :
    { iso : A ≅ B // (sheafCompose J (forget CommRingCat.{w})).map iso.hom = e.hom } :=
  let homU (U : Cᵒᵖ) : A.obj.obj U ⟶ B.obj.obj U :=
    CommRingCat.ofHom
      { toFun (x : A.obj.obj U) : B.obj.obj U := e.hom.hom.app U x
        map_one' := hOne U
        map_mul' x y := hMul U x y
        map_zero' := by
          have h00 := hAdd U 0 0
          rw [add_zero] at h00
          exact add_left_cancel (h00.symm.trans (add_zero _).symm)
        map_add' x y := hAdd U x y }
  let hom : A ⟶ B :=
    ⟨{ app := homU
       naturality {U V} g := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro x
        exact ConcreteCategory.congr_hom (CC := fun X => X) (e.hom.hom.naturality g) x }⟩
  have hbi : ∀ U, Function.Bijective (homU U).hom := fun U =>
    (ConcreteCategory.isIso_iff_bijective (e.hom.hom.app U)).mp
      (inferInstanceAs (IsIso (e.hom.hom.app U)))
  let invU (U : Cᵒᵖ) : B.obj.obj U ⟶ A.obj.obj U :=
    CommRingCat.ofHom (RingEquiv.ofBijective (homU U).hom (hbi U)).symm.toRingHom
  let inv : B ⟶ A :=
    ⟨{ app := invU
       naturality {U V} g := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro y
        apply (hbi V).1
        have h1 : (homU V).hom ((invU V).hom ((B.obj.map g).hom y)) = (B.obj.map g).hom y :=
          (RingEquiv.ofBijective (homU V).hom (hbi V)).apply_symm_apply _
        have h2 : (homU V).hom ((A.obj.map g).hom ((invU U).hom y)) =
            (B.obj.map g).hom ((homU U).hom ((invU U).hom y)) :=
          ConcreteCategory.congr_hom (CC := fun X => X) (e.hom.hom.naturality g) ((invU U).hom y)
        have h3 : (homU U).hom ((invU U).hom y) = y :=
          (RingEquiv.ofBijective (homU U).hom (hbi U)).apply_symm_apply y
        exact h1.trans ((congrArg (B.obj.map g).hom h3.symm).trans h2.symm) }⟩
  ⟨{ hom := hom
     inv := inv
     hom_inv_id := by
       apply Sheaf.hom_ext; ext U x
       exact (RingEquiv.ofBijective (homU U).hom (hbi U)).symm_apply_apply x
     inv_hom_id := by
       apply Sheaf.hom_ext; ext U y
       exact (RingEquiv.ofBijective (homU U).hom (hbi U)).apply_symm_apply y }, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- Direct image commutes with forming trivial square-zero extensions of sheaves of commutative
rings, intertwining `fst`, `inl`, and module morphisms. -/
private theorem ringedDirectImage_trivSqZeroExtSheaf_exists
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (d : RingedToposMorphism R B) :
    let f := d.geometric
    let B' := (ringedDirectImage f).obj B
    ∃ (e : ∀ L : SheafOfModules.{w} (ringCatSheaf B),
        trivSqZeroExtSheaf B' (moduleDirectImageOverDirectImageRing d L) ≅
          (ringedDirectImage f).obj (trivSqZeroExtSheaf B L)),
      (∀ L, (e L).hom ≫ (ringedDirectImage f).map (trivSqZeroExtSheaf_fst B L) =
        trivSqZeroExtSheaf_fst B' (moduleDirectImageOverDirectImageRing d L)) ∧
      (∀ L, trivSqZeroExtSheaf_inl B' (moduleDirectImageOverDirectImageRing d L) ≫ (e L).hom =
        (ringedDirectImage f).map (trivSqZeroExtSheaf_inl B L)) ∧
      (∀ {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)} (g : L₁ ⟶ L₂),
        let g' : moduleDirectImageOverDirectImageRing d L₁ ⟶
            moduleDirectImageOverDirectImageRing d L₂ :=
          { val :=
              { app U := ModuleCat.ofHom
                  (X := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
                  (Y := (moduleDirectImageOverDirectImageRing d L₂).val.obj U)
                  { toFun := ((d.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
                      sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U)
                    map_add' := fun x y => (moduleDirectImageMapLaws d g U).1 x y
                    map_smul' := fun s x => by
                      letI : @BraidedCategory (Sheaf J (Type w)) _
                          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
                        BraidedCategory.ofCartesianMonoidalCategory
                      letI : @BraidedCategory (Sheaf K (Type w)) _
                          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
                        BraidedCategory.ofCartesianMonoidalCategory
                      letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
                      letI : PreservesFiniteProducts f.R := inferInstance
                      letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
                      let SB := (sheafCompose K (forget CommRingCat.{w})).obj B
                      let X₁ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
                        sheafCompose K (forget AddCommGrpCat.{w})).obj L₁
                      let X₂ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
                        sheafCompose K (forget AddCommGrpCat.{w})).obj L₂
                      let gSet : X₁ ⟶ X₂ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
                        sheafCompose K (forget AddCommGrpCat.{w})).map g
                      have hsm : (𝟙 SB ⊗ₘ gSet) ≫ moduleSheafScalarAction B L₂ =
                          moduleSheafScalarAction B L₁ ≫ gSet := by
                        apply Sheaf.hom_ext; ext V ⟨r, m⟩
                        exact (LinearMap.map_smul (g.val.app V).hom r m).symm
                      have hcomm : (𝟙 (f.R.obj SB) ⊗ₘ f.R.map gSet) ≫
                          (μ f.R SB X₂ ≫ f.R.map (moduleSheafScalarAction B L₂)) =
                          (μ f.R SB X₁ ≫ f.R.map (moduleSheafScalarAction B L₁)) ≫ f.R.map gSet := by
                        rw [← Category.assoc, ← f.R.map_id, Functor.LaxMonoidal.μ_natural,
                          Category.assoc, ← f.R.map_comp, hsm, f.R.map_comp, Category.assoc]
                      exact (congrArg (fun m => m.hom.app U (s, x)) hcomm).symm }
                naturality := fun {U V} k => by
                  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                  exact ConcreteCategory.congr_hom (CC := fun X => X)
                    ((f.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
                      sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.naturality k) x } }
        trivSqZeroExtSheaf_map B' g' ≫ (e L₂).hom =
          (e L₁).hom ≫ (ringedDirectImage f).map (trivSqZeroExtSheaf_map B g)) := by
  let f := d.geometric
  let B' := (ringedDirectImage f).obj B
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let SB := (sheafCompose K (forget CommRingCat.{w})).obj B
  letI : CommRingObj SB := ((sheafCommRingEquivCommRingObj K).functor.obj B).commRingObj
  letI : MonObj (f.R.obj SB) := f.R.monObjObj SB
  letI : AddGrpObj (f.R.obj SB) := f.R.addGrpObjObj
  have hinv_fst : ∀ (X Y : Sheaf K (Type w)),
      inv (μ f.R X Y) ≫ fst (f.R.obj X) (f.R.obj Y) = f.R.map (fst X Y) := by
    intro X Y
    rw [← Functor.Monoidal.μ_fst, IsIso.inv_hom_id_assoc]
  have hinv_snd : ∀ (X Y : Sheaf K (Type w)),
      inv (μ f.R X Y) ≫ snd (f.R.obj X) (f.R.obj Y) = f.R.map (snd X Y) := by
    intro X Y
    rw [← Functor.Monoidal.μ_snd, IsIso.inv_hom_id_assoc]
  let eT (L : SheafOfModules.{w} (ringCatSheaf B)) :
      SB ⊗ (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj L ≅
      (sheafCompose K (forget CommRingCat.{w})).obj (trivSqZeroExtSheaf B L) :=
    { hom := ⟨{ app U := TypeCat.ofHom fun p : B.obj.obj U × L.val.obj U =>
                  (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 :
                    TrivSqZeroExt (B.obj.obj U) (L.val.obj U))
                naturality {U V} k := by
                  ext p
                  let r : B.obj.obj U := p.1
                  let m : L.val.obj U := p.2
                  apply TrivSqZeroExt.ext
                  · change (TrivSqZeroExt.inl ((B.obj.map k).hom r) +
                        TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map k m))).fst =
                      (TrivSqZeroExt.inl ((B.obj.map k).hom
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).fst) +
                        TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map k
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).snd))).fst
                    simp only [trivSqZeroExt_fst_inl_add_inr]
                  · change (TrivSqZeroExt.inl ((B.obj.map k).hom r) +
                        TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map k m))).snd =
                      (TrivSqZeroExt.inl ((B.obj.map k).hom
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).fst) +
                        TrivSqZeroExt.inr (id (α := L.val.obj V) (L.val.map k
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).snd))).snd
                    simp only [trivSqZeroExt_snd_inl_add_inr] }⟩
      inv := ⟨{ app U := TypeCat.ofHom fun x : TrivSqZeroExt (B.obj.obj U) (L.val.obj U) => (x.fst, x.snd)
                naturality {U V} k := by
                  ext x
                  exact Prod.ext
                    (trivSqZeroExt_fst_inl_add_inr ((B.obj.map k).hom x.fst)
                      (id (α := L.val.obj V) (L.val.map k x.snd)))
                    (trivSqZeroExt_snd_inl_add_inr ((B.obj.map k).hom x.fst)
                      (id (α := L.val.obj V) (L.val.map k x.snd))) }⟩
      hom_inv_id := by
        apply Sheaf.hom_ext; ext U p
        let r : B.obj.obj U := p.1
        let m : L.val.obj U := p.2
        exact Prod.ext (trivSqZeroExt_fst_inl_add_inr r m)
          (trivSqZeroExt_snd_inl_add_inr r m)
      inv_hom_id := by
        apply Sheaf.hom_ext; ext U x
        exact trivSqZeroExt_inl_fst_add_inr_snd x }
  let eDom (L : SheafOfModules.{w} (ringCatSheaf B)) :
      (sheafCompose J (forget CommRingCat.{w})).obj
          (trivSqZeroExtSheaf B' (moduleDirectImageOverDirectImageRing d L)) ≅
        f.R.obj SB ⊗ f.R.obj ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj L) :=
    { hom := ⟨{ app U := TypeCat.ofHom fun x :
                  TrivSqZeroExt (B'.obj.obj U) ((moduleDirectImageOverDirectImageRing d L).val.obj U) =>
                  (x.fst, x.snd)
                naturality {U V} k := by
                  ext x
                  exact Prod.ext
                    (trivSqZeroExt_fst_inl_add_inr ((B'.obj.map k).hom x.fst)
                      (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                        ((moduleDirectImageOverDirectImageRing d L).val.map k x.snd)))
                    (trivSqZeroExt_snd_inl_add_inr ((B'.obj.map k).hom x.fst)
                      (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                        ((moduleDirectImageOverDirectImageRing d L).val.map k x.snd))) }⟩
      inv := ⟨{ app U := TypeCat.ofHom fun p :
                  B'.obj.obj U × (moduleDirectImageOverDirectImageRing d L).val.obj U =>
                  (TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2 :
                    TrivSqZeroExt (B'.obj.obj U) ((moduleDirectImageOverDirectImageRing d L).val.obj U))
                naturality {U V} k := by
                  ext p
                  let r : B'.obj.obj U := p.1
                  let m : (moduleDirectImageOverDirectImageRing d L).val.obj U := p.2
                  apply TrivSqZeroExt.ext
                  · change (TrivSqZeroExt.inl ((B'.obj.map k).hom r) +
                        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                          ((moduleDirectImageOverDirectImageRing d L).val.map k m))).fst =
                      (TrivSqZeroExt.inl ((B'.obj.map k).hom
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).fst) +
                        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                          ((moduleDirectImageOverDirectImageRing d L).val.map k
                            (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).snd))).fst
                    simp only [trivSqZeroExt_fst_inl_add_inr]
                  · change (TrivSqZeroExt.inl ((B'.obj.map k).hom r) +
                        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                          ((moduleDirectImageOverDirectImageRing d L).val.map k m))).snd =
                      (TrivSqZeroExt.inl ((B'.obj.map k).hom
                          (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).fst) +
                        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L).val.obj V)
                          ((moduleDirectImageOverDirectImageRing d L).val.map k
                            (TrivSqZeroExt.inl r + TrivSqZeroExt.inr m).snd))).snd
                    simp only [trivSqZeroExt_snd_inl_add_inr] }⟩
      hom_inv_id := by
        apply Sheaf.hom_ext; ext U x
        exact trivSqZeroExt_inl_fst_add_inr_snd x
      inv_hom_id := by
        apply Sheaf.hom_ext; ext U p
        let r : B'.obj.obj U := p.1
        let m : (moduleDirectImageOverDirectImageRing d L).val.obj U := p.2
        exact Prod.ext (trivSqZeroExt_fst_inl_add_inr r m)
          (trivSqZeroExt_snd_inl_add_inr r m) }
  let eSet (L : SheafOfModules.{w} (ringCatSheaf B)) :
      (sheafCompose J (forget CommRingCat.{w})).obj
          (trivSqZeroExtSheaf B' (moduleDirectImageOverDirectImageRing d L)) ≅
        (sheafCompose J (forget CommRingCat.{w})).obj
          ((ringedDirectImage f).obj (trivSqZeroExtSheaf B L)) :=
    eDom L ≪≫ asIso (μ f.R SB _) ≪≫ f.R.mapIso (eT L)
  have hbuild : ∀ (L : SheafOfModules.{w} (ringCatSheaf B)),
      ∃ iso : trivSqZeroExtSheaf B' (moduleDirectImageOverDirectImageRing d L) ≅
          (ringedDirectImage f).obj (trivSqZeroExtSheaf B L),
        (sheafCompose J (forget CommRingCat.{w})).map iso.hom = (eSet L).hom := by
    intro L
    let XL := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj L
    let ST := (sheafCompose K (forget CommRingCat.{w})).obj (trivSqZeroExtSheaf B L)
    letI : AddGrpObj XL := moduleSheafAdditiveObject B L
    letI : CommRingObj ST := ((sheafCommRingEquivCommRingObj K).functor.obj (trivSqZeroExtSheaf B L)).commRingObj
    letI : AddGrpObj (f.R.obj XL) := f.R.addGrpObjObj
    letI : MonObj (f.R.obj ST) := f.R.monObjObj ST
    letI : AddGrpObj (f.R.obj ST) := f.R.addGrpObjObj
    let eProd : f.R.obj SB ⊗ f.R.obj XL ≅ f.R.obj ST := asIso (μ f.R SB XL) ≪≫ f.R.mapIso (eT L)
    let L' := moduleDirectImageOverDirectImageRing d L
    let T' := (ringedDirectImage f).obj (trivSqZeroExtSheaf B L)
    let mulSX : (SB ⊗ XL) ⊗ (SB ⊗ XL) ⟶ SB ⊗ XL :=
      lift
        (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ MonObj.mul (X := SB))
        (lift
          (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ moduleSheafScalarAction B L)
          (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ moduleSheafScalarAction B L) ≫
          AddMonObj.add (X := XL))
    have hMul_eT : mulSX ≫ (eT L).hom = ((eT L).hom ⊗ₘ (eT L).hom) ≫ MonObj.mul (X := ST) := by
      apply Sheaf.hom_ext; ext U ⟨⟨r₁, m₁⟩, ⟨r₂, m₂⟩⟩
      let r₁' : B.obj.obj U := r₁
      let r₂' : B.obj.obj U := r₂
      let m₁' : L.val.obj U := m₁
      let m₂' : L.val.obj U := m₂
      exact (trivSqZeroExt_mul_inl_add_inr r₁' r₂' m₁' m₂').symm
    have hAdd_eProd : ∀ (U : Cᵒᵖ) (p q : B'.obj.obj U × L'.val.obj U),
        let val : B'.obj.obj U × L'.val.obj U → T'.obj.obj U := fun z => eProd.hom.hom.app U z
        val (p.1 + q.1, p.2 + q.2) = val p + val q := by
      intro U p q
      let addSX : (SB ⊗ XL) ⊗ (SB ⊗ XL) ⟶ SB ⊗ XL :=
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ AddMonObj.add (X := SB))
          (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ AddMonObj.add (X := XL))
      let addFX : (f.R.obj SB ⊗ f.R.obj XL) ⊗ (f.R.obj SB ⊗ f.R.obj XL) ⟶
          f.R.obj SB ⊗ f.R.obj XL :=
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ AddMonObj.add (X := f.R.obj SB))
          (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ AddMonObj.add (X := f.R.obj XL))
      have hdiag : addFX ≫ eProd.hom = (eProd.hom ⊗ₘ eProd.hom) ≫ AddMonObj.add (X := f.R.obj ST) := by
        have hmid : addSX ≫ (eT L).hom = ((eT L).hom ⊗ₘ (eT L).hom) ≫ AddMonObj.add (X := ST) := by
          apply Sheaf.hom_ext; ext V ⟨⟨r₁, m₁⟩, ⟨r₂, m₂⟩⟩
          let r₁' : B.obj.obj V := r₁
          let r₂' : B.obj.obj V := r₂
          let m₁' : L.val.obj V := m₁
          let m₂' : L.val.obj V := m₂
          exact (trivSqZeroExt_add_inl_add_inr r₁' r₂' m₁' m₂').symm
        have hcomm := congrArg (fun m => μ f.R _ _ ≫ f.R.map m) hmid
        simp only [Functor.map_comp] at hcomm
        have hL : addFX ≫ μ f.R SB XL =
            (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫ f.R.map addSX := by
          apply (cancel_mono (inv (μ f.R SB XL))).mp
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [addFX, lift_fst, Category.assoc]
            rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp]
            change lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ μ f.R SB SB ≫ f.R.map (AddMonObj.add (X := SB)) =
              (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
                f.R.map (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) ≫ f.R.map (AddMonObj.add (X := SB))
            simp only [← Category.assoc]
            apply congrArg (· ≫ f.R.map (AddMonObj.add (X := SB)))
            apply (cancel_mono (inv (μ f.R SB SB))).mp
            simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            apply CartesianMonoidalCategory.hom_ext
            · simp only [lift_fst, Category.assoc]
              rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_fst,
                ← Category.assoc, tensorHom_fst, Category.assoc, Functor.Monoidal.μ_fst]
            · simp only [lift_snd, Category.assoc]
              rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_snd,
                ← Category.assoc, tensorHom_snd, Category.assoc, Functor.Monoidal.μ_fst]
          · simp only [addFX, lift_snd, Category.assoc]
            rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp]
            change lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ μ f.R XL XL ≫ f.R.map (AddMonObj.add (X := XL)) =
              (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
                f.R.map (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _)) ≫ f.R.map (AddMonObj.add (X := XL))
            simp only [← Category.assoc]
            apply congrArg (· ≫ f.R.map (AddMonObj.add (X := XL)))
            apply (cancel_mono (inv (μ f.R XL XL))).mp
            simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            apply CartesianMonoidalCategory.hom_ext
            · simp only [lift_fst, Category.assoc]
              rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_fst,
                ← Category.assoc, tensorHom_fst, Category.assoc, Functor.Monoidal.μ_snd]
            · simp only [lift_snd, Category.assoc]
              rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_snd,
                ← Category.assoc, tensorHom_snd, Category.assoc, Functor.Monoidal.μ_snd]
        have hR : (eProd.hom ⊗ₘ eProd.hom) ≫ AddMonObj.add (X := f.R.obj ST) =
            (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
              f.R.map ((eT L).hom ⊗ₘ (eT L).hom) ≫ f.R.map (AddMonObj.add (X := ST)) := by
          dsimp only [eProd, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
          rw [← tensorHom_comp_tensorHom, Category.assoc]
          change (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ (f.R.map (eT L).hom ⊗ₘ f.R.map (eT L).hom) ≫
              μ f.R ST ST ≫ f.R.map (AddMonObj.add (X := ST)) = _
          rw [← Category.assoc (f.R.map (eT L).hom ⊗ₘ f.R.map (eT L).hom),
            Functor.LaxMonoidal.μ_natural, Category.assoc]
        calc addFX ≫ eProd.hom
            = (addFX ≫ μ f.R SB XL) ≫ f.R.map (eT L).hom := by
                simp only [eProd, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
          _ = (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫
                (μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫ f.R.map addSX ≫ f.R.map (eT L).hom) := by
                rw [hL]; simp only [Category.assoc]
          _ = _ := by rw [hcomm, hR]
      exact congrArg (fun m => m.hom.app U (p, q)) hdiag
    have hOne_eProd : ∀ (U : Cᵒᵖ),
        let val : B'.obj.obj U × L'.val.obj U → T'.obj.obj U := fun z => eProd.hom.hom.app U z
        val ((1 : B'.obj.obj U), (0 : L'.val.obj U)) = (1 : T'.obj.obj U) := by
      intro U
      have hdiag : lift (MonObj.one (X := f.R.obj SB)) (AddMonObj.zero (X := f.R.obj XL)) ≫
          eProd.hom = MonObj.one (X := f.R.obj ST) := by
        have hmid : lift (MonObj.one (X := SB)) (AddMonObj.zero (X := XL)) ≫ (eT L).hom =
            MonObj.one (X := ST) := by
          apply Sheaf.hom_ext; ext V _
          apply TrivSqZeroExt.ext
          · exact trivSqZeroExt_fst_inl_add_inr (1 : B.obj.obj V) (0 : L.val.obj V)
          · exact trivSqZeroExt_snd_inl_add_inr (1 : B.obj.obj V) (0 : L.val.obj V)
        have h1 : lift (MonObj.one (X := f.R.obj SB)) (AddMonObj.zero (X := f.R.obj XL)) ≫
            μ f.R SB XL = ε f.R ≫ f.R.map (lift (MonObj.one (X := SB)) (AddMonObj.zero (X := XL))) := by
          apply (cancel_mono (inv (μ f.R SB XL))).mp
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [lift_fst, Category.assoc]
            rw [hinv_fst, ← f.R.map_comp, lift_fst]; rfl
          · simp only [lift_snd, Category.assoc]
            rw [hinv_snd, ← f.R.map_comp, lift_snd]; rfl
        calc lift (MonObj.one (X := f.R.obj SB)) (AddMonObj.zero (X := f.R.obj XL)) ≫
                μ f.R SB XL ≫ f.R.map (eT L).hom
            = (lift (MonObj.one (X := f.R.obj SB)) (AddMonObj.zero (X := f.R.obj XL)) ≫
                μ f.R SB XL) ≫ f.R.map (eT L).hom := by simp only [Category.assoc]
          _ = ε f.R ≫ f.R.map (lift (MonObj.one (X := SB)) (AddMonObj.zero (X := XL)) ≫ (eT L).hom) := by
                rw [h1, Category.assoc, ← f.R.map_comp]
          _ = MonObj.one (X := f.R.obj ST) := by rw [hmid]; rfl
      exact congrArg (fun m => m.hom.app U PUnit.unit) hdiag
    have hMul_eProd : ∀ (U : Cᵒᵖ) (p q : B'.obj.obj U × L'.val.obj U),
        let val : B'.obj.obj U × L'.val.obj U → T'.obj.obj U := fun z => eProd.hom.hom.app U z
        val (p.1 * q.1, p.1 • q.2 + q.1 • p.2) = val p * val q := by
      intro U p q
      let act := μ f.R SB XL ≫ f.R.map (moduleSheafScalarAction B L)
      let mulFX : (f.R.obj SB ⊗ f.R.obj XL) ⊗ (f.R.obj SB ⊗ f.R.obj XL) ⟶
          f.R.obj SB ⊗ f.R.obj XL :=
        lift
          (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ MonObj.mul (X := f.R.obj SB))
          (lift
            (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ act)
            (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ act) ≫
            AddMonObj.add (X := f.R.obj XL))
      have hdiag : mulFX ≫ eProd.hom = (eProd.hom ⊗ₘ eProd.hom) ≫ MonObj.mul (X := f.R.obj ST) := by
        have hcomm := congrArg (fun m => μ f.R _ _ ≫ f.R.map m) hMul_eT
        simp only [Functor.map_comp] at hcomm
        have hL : mulFX ≫ μ f.R SB XL =
            (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫ f.R.map mulSX := by
          apply (cancel_mono (inv (μ f.R SB XL))).mp
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
          apply CartesianMonoidalCategory.hom_ext
          · simp only [mulFX, lift_fst, Category.assoc]
            rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp]
            change lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ μ f.R SB SB ≫ f.R.map (MonObj.mul (X := SB)) =
              (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
                f.R.map (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _)) ≫ f.R.map (MonObj.mul (X := SB))
            simp only [← Category.assoc]
            apply congrArg (· ≫ f.R.map (MonObj.mul (X := SB)))
            apply (cancel_mono (inv (μ f.R SB SB))).mp
            simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            apply CartesianMonoidalCategory.hom_ext
            · simp only [lift_fst, Category.assoc]
              rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_fst,
                ← Category.assoc, tensorHom_fst, Category.assoc, Functor.Monoidal.μ_fst]
            · simp only [lift_snd, Category.assoc]
              rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp,
                ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_snd,
                ← Category.assoc, tensorHom_snd, Category.assoc, Functor.Monoidal.μ_fst]
          · simp only [mulFX, lift_snd, Category.assoc]
            rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp]
            change lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ act)
                (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ act) ≫
                μ f.R XL XL ≫ f.R.map (AddMonObj.add (X := XL)) =
              (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
                f.R.map (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) ≫ moduleSheafScalarAction B L)
                  (lift (snd _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ moduleSheafScalarAction B L)) ≫
                f.R.map (AddMonObj.add (X := XL))
            simp only [← Category.assoc]
            apply congrArg (· ≫ f.R.map (AddMonObj.add (X := XL)))
            apply (cancel_mono (inv (μ f.R XL XL))).mp
            simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            apply CartesianMonoidalCategory.hom_ext
            · simp only [lift_fst, Category.assoc]
              rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp]
              dsimp only [act]
              simp only [← Category.assoc]
              apply congrArg (· ≫ f.R.map (moduleSheafScalarAction B L))
              apply (cancel_mono (inv (μ f.R SB XL))).mp
              simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
              apply CartesianMonoidalCategory.hom_ext
              · simp only [lift_fst, Category.assoc]
                rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp,
                  ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_fst,
                  ← Category.assoc, tensorHom_fst, Category.assoc, Functor.Monoidal.μ_fst]
              · simp only [lift_snd, Category.assoc]
                rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp,
                  ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_snd,
                  ← Category.assoc, tensorHom_snd, Category.assoc, Functor.Monoidal.μ_snd]
            · simp only [lift_snd, Category.assoc]
              rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp]
              dsimp only [act]
              simp only [← Category.assoc]
              apply congrArg (· ≫ f.R.map (moduleSheafScalarAction B L))
              apply (cancel_mono (inv (μ f.R SB XL))).mp
              simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
              apply CartesianMonoidalCategory.hom_ext
              · simp only [lift_fst, Category.assoc]
                rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_comp,
                  ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_snd,
                  ← Category.assoc, tensorHom_snd, Category.assoc, Functor.Monoidal.μ_fst]
              · simp only [lift_snd, Category.assoc]
                rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp,
                  ← Category.assoc (μ f.R (SB ⊗ XL) (SB ⊗ XL)), Functor.Monoidal.μ_fst,
                  ← Category.assoc, tensorHom_fst, Category.assoc, Functor.Monoidal.μ_snd]
        have hR : (eProd.hom ⊗ₘ eProd.hom) ≫ MonObj.mul (X := f.R.obj ST) =
            (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫
              f.R.map ((eT L).hom ⊗ₘ (eT L).hom) ≫ f.R.map (MonObj.mul (X := ST)) := by
          dsimp only [eProd, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
          rw [← tensorHom_comp_tensorHom, Category.assoc]
          change (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫ (f.R.map (eT L).hom ⊗ₘ f.R.map (eT L).hom) ≫
              μ f.R ST ST ≫ f.R.map (MonObj.mul (X := ST)) = _
          rw [← Category.assoc (f.R.map (eT L).hom ⊗ₘ f.R.map (eT L).hom),
            Functor.LaxMonoidal.μ_natural, Category.assoc]
        calc mulFX ≫ eProd.hom
            = (mulFX ≫ μ f.R SB XL) ≫ f.R.map (eT L).hom := by
                simp only [eProd, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
          _ = (μ f.R SB XL ⊗ₘ μ f.R SB XL) ≫
                (μ f.R (SB ⊗ XL) (SB ⊗ XL) ≫ f.R.map mulSX ≫ f.R.map (eT L).hom) := by
                rw [hL]; simp only [Category.assoc]
          _ = _ := by rw [hcomm, hR]
      exact congrArg (fun m => m.hom.app U (p, q)) hdiag
    have hbuilt := ringSheafIsoOfSetIso
      (trivSqZeroExtSheaf B' L') T' (eSet L)
      (fun U => hOne_eProd U)
      (fun U x y => hAdd_eProd U (x.fst, x.snd) (y.fst, y.snd))
      (fun U x y => hMul_eProd U (x.fst, x.snd) (y.fst, y.snd))
    exact ⟨hbuilt.1, hbuilt.2⟩
  choose buildIso hbuildIso using hbuild
  refine ⟨buildIso, ?_, ?_, ?_⟩
  · intro L
    apply Sheaf.hom_ext; ext U x
    let XL := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj L
    have hfst : (eT L).hom ≫ (sheafCompose K (forget CommRingCat.{w})).map
        (trivSqZeroExtSheaf_fst B L) = fst SB XL := by
      apply Sheaf.hom_ext; ext V p
      let r : B.obj.obj V := p.1
      let m : L.val.obj V := p.2
      exact trivSqZeroExt_fst_inl_add_inr r m
    have h1 : (eSet L).hom ≫ f.R.map ((sheafCompose K (forget CommRingCat.{w})).map
        (trivSqZeroExtSheaf_fst B L)) =
        (sheafCompose J (forget CommRingCat.{w})).map
          (trivSqZeroExtSheaf_fst B' (moduleDirectImageOverDirectImageRing d L)) := by
      dsimp only [eSet, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
      rw [Category.assoc, Category.assoc, ← f.R.map_comp, hfst, Functor.Monoidal.μ_fst]
      apply Sheaf.hom_ext; ext V y; rfl
    have h2 : ((sheafCompose J (forget CommRingCat.{w})).map (buildIso L).hom ≫
        (sheafCompose J (forget CommRingCat.{w})).map
          ((ringedDirectImage f).map (trivSqZeroExtSheaf_fst B L))).hom.app U x =
        ((sheafCompose J (forget CommRingCat.{w})).map
          (trivSqZeroExtSheaf_fst B' (moduleDirectImageOverDirectImageRing d L))).hom.app U x := by
      rw [hbuildIso L]
      exact congrArg (fun m => m.hom.app U x) h1
    exact h2
  · intro L
    apply Sheaf.hom_ext; ext U r
    let XL := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj L
    letI : AddGrpObj XL := moduleSheafAdditiveObject B L
    letI : AddGrpObj (f.R.obj XL) := f.R.addGrpObjObj
    have hinl : lift (𝟙 SB) (toUnit SB ≫ AddMonObj.zero (X := XL)) ≫ (eT L).hom =
        (sheafCompose K (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_inl B L) := by
      apply Sheaf.hom_ext; ext V s
      let s' : B.obj.obj V := s
      apply TrivSqZeroExt.ext
      · exact trivSqZeroExt_fst_inl_add_inr s' (0 : L.val.obj V)
      · exact trivSqZeroExt_snd_inl_add_inr s' (0 : L.val.obj V)
    have hmu : lift (𝟙 (f.R.obj SB)) (toUnit (f.R.obj SB) ≫ AddMonObj.zero (X := f.R.obj XL)) ≫
        μ f.R SB XL = f.R.map (lift (𝟙 SB) (toUnit SB ≫ AddMonObj.zero (X := XL))) := by
      apply (cancel_mono (inv (μ f.R SB XL))).mp
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc]
        rw [hinv_fst, ← f.R.map_comp, lift_fst, f.R.map_id]
      · simp only [lift_snd, Category.assoc]
        rw [hinv_snd, ← f.R.map_comp, lift_snd, f.R.map_comp]
        change toUnit (f.R.obj SB) ≫ ε f.R ≫ f.R.map (AddMonObj.zero (X := XL)) = _
        rw [← Category.assoc]
        congr 1
        apply (cancel_mono (inv (ε f.R))).mp
        exact toUnit_unique _ _
    have h1 : (sheafCompose J (forget CommRingCat.{w})).map
          (trivSqZeroExtSheaf_inl B' (moduleDirectImageOverDirectImageRing d L)) ≫
          (eSet L).hom =
        f.R.map ((sheafCompose K (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_inl B L)) := by
      have hdom : (sheafCompose J (forget CommRingCat.{w})).map
            (trivSqZeroExtSheaf_inl B' (moduleDirectImageOverDirectImageRing d L)) ≫ (eDom L).hom =
          lift (𝟙 (f.R.obj SB)) (toUnit (f.R.obj SB) ≫ AddMonObj.zero (X := f.R.obj XL)) := by
        apply Sheaf.hom_ext; ext V s; exact Prod.ext rfl rfl
      dsimp only [eSet, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
      rw [← Category.assoc, ← Category.assoc, hdom, Category.assoc, ← Category.assoc _ (μ f.R SB XL),
        hmu, ← f.R.map_comp, hinl]
    have h2 : ((sheafCompose J (forget CommRingCat.{w})).map
          (trivSqZeroExtSheaf_inl B' (moduleDirectImageOverDirectImageRing d L)) ≫
          (sheafCompose J (forget CommRingCat.{w})).map (buildIso L).hom).hom.app U r =
        ((sheafCompose J (forget CommRingCat.{w})).map
          ((ringedDirectImage f).map (trivSqZeroExtSheaf_inl B L))).hom.app U r := by
      rw [hbuildIso L]
      exact congrArg (fun m => m.hom.app U r) h1
    exact h2
  · intro L₁ L₂ g g'
    apply Sheaf.hom_ext; ext U x
    let X₁ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj L₁
    let X₂ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj L₂
    let gSet : X₁ ⟶ X₂ := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).map g
    have hmap : (𝟙 SB ⊗ₘ gSet) ≫ (eT L₂).hom =
        (eT L₁).hom ≫ (sheafCompose K (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_map B g) := by
      apply Sheaf.hom_ext; ext V ⟨s, m⟩
      let s' : B.obj.obj V := s
      let m' : L₁.val.obj V := m
      apply TrivSqZeroExt.ext
      · change (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr (g.val.app V m')).fst =
          (TrivSqZeroExt.inl (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr m').fst +
            TrivSqZeroExt.inr (g.val.app V (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr m').snd)).fst
        simp only [trivSqZeroExt_fst_inl_add_inr]
      · change (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr (g.val.app V m')).snd =
          (TrivSqZeroExt.inl (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr m').fst +
            TrivSqZeroExt.inr (g.val.app V (TrivSqZeroExt.inl s' + TrivSqZeroExt.inr m').snd)).snd
        simp only [trivSqZeroExt_snd_inl_add_inr]
    have hdom : (sheafCompose J (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_map B' g') ≫
        (eDom L₂).hom = (eDom L₁).hom ≫ (𝟙 (f.R.obj SB) ⊗ₘ f.R.map gSet) := by
      apply Sheaf.hom_ext; ext V y
      exact Prod.ext (trivSqZeroExt_fst_inl_add_inr y.fst (g'.val.app V y.snd))
        (trivSqZeroExt_snd_inl_add_inr y.fst (g'.val.app V y.snd))
    have h1 : (sheafCompose J (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_map B' g') ≫
          (eSet L₂).hom =
        (eSet L₁).hom ≫ f.R.map ((sheafCompose K (forget CommRingCat.{w})).map
          (trivSqZeroExtSheaf_map B g)) := by
      dsimp only [eSet, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
      rw [← Category.assoc, ← Category.assoc, hdom, Category.assoc, Category.assoc,
        ← Category.assoc (𝟙 (f.R.obj SB) ⊗ₘ f.R.map gSet), ← f.R.map_id,
        Functor.LaxMonoidal.μ_natural, Category.assoc, ← f.R.map_comp, hmap, f.R.map_comp]
      simp only [Category.assoc]
      rfl
    have h2 : ((sheafCompose J (forget CommRingCat.{w})).map (trivSqZeroExtSheaf_map B' g') ≫
          (sheafCompose J (forget CommRingCat.{w})).map (buildIso L₂).hom).hom.app U x =
        ((sheafCompose J (forget CommRingCat.{w})).map (buildIso L₁).hom ≫
          (sheafCompose J (forget CommRingCat.{w})).map
            ((ringedDirectImage f).map (trivSqZeroExtSheaf_map B g))).hom.app U x := by
      rw [hbuildIso L₁, hbuildIso L₂]
      exact congrArg (fun m => m.hom.app U x) h1
    exact h2

/-- Maps out of the sheafified augmented differential module correspond naturally to derivations
into the target sheaf of modules with scalars restricted along the augmentation. -/
private def sheafifiedAugmentedHomEquivDerivation
    {D : Type w} [SmallCategory.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A S B : Sheaf K CommRingCat.{w}} (α : A ⟶ S) (r : S ⟶ B)
    {c : A.obj ⟶ B.obj} (hc : α.hom ≫ r.hom = c)
    (L : SheafOfModules.{w} (ringCatSheaf B)) :
    let P := Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c)
    ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule P) ⟶ L) ≃
      Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 D)
        (R := (ringCatSheaf B).obj)
        (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).obj L.val) α.hom :=
  let P := Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c)
  let adjSh := PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf B)
    (𝟙 (ringCatSheaf B).obj)
  let eId : (PresheafCotangent.augmentedModule P ⟶
        (PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf B).obj)).obj L.val) ≃
      (PresheafCotangent.augmentedModule P ⟶ L.val) :=
    Iso.homCongr (Iso.refl _) ((Stacks.PresheafOfModules.restrictScalarsId (ringCatSheaf B).obj).app L.val)
  (adjSh.homEquiv (PresheafCotangent.augmentedModule P) L).trans
    (eId.trans (PresheafCotangent.augmentedModule_derivationEquiv P L.val).choose)

/-- Naturality of `sheafifiedAugmentedHomEquivDerivation` in the target module `L`. -/
private theorem sheafifiedAugmentedHomEquivDerivation_comp
    {D : Type w} [SmallCategory.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A S B : Sheaf K CommRingCat.{w}} (α : A ⟶ S) (r : S ⟶ B)
    {c : A.obj ⟶ B.obj} (hc : α.hom ≫ r.hom = c)
    {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)}
    (f : (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
      (PresheafCotangent.augmentedModule
        (Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c))) ⟶ L₁)
    (g : L₁ ⟶ L₂) (U : Dᵒᵖ) (x : S.obj.obj U) :
    (sheafifiedAugmentedHomEquivDerivation α r hc L₂ (f ≫ g)).d x =
      ((PresheafOfModules.pushforward.{w} (F := 𝟭 D)
        (R := (ringCatSheaf B).obj)
        (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).map g.val).app U
        ((sheafifiedAugmentedHomEquivDerivation α r hc L₁ f).d x) := by
  let P := Over.mk (Under.homMk r.hom hc : Under.mk α.hom ⟶ Under.mk c)
  let adjSh := PresheafOfModules.sheafificationAdjunction.{w} (R := ringCatSheaf B)
    (𝟙 (ringCatSheaf B).obj)
  let he₂ := (PresheafCotangent.augmentedModule_derivationEquiv P L₂.val).choose_spec
  let he₁ := (PresheafCotangent.augmentedModule_derivationEquiv P L₁.val).choose_spec
  let m₂ : PresheafCotangent.augmentedModule P ⟶ L₂.val :=
    𝟙 _ ≫ adjSh.homEquiv (PresheafCotangent.augmentedModule P) L₂ (f ≫ g) ≫
      (Stacks.PresheafOfModules.restrictScalarsId (ringCatSheaf B).obj).hom.app L₂.val
  let m₁ : PresheafCotangent.augmentedModule P ⟶ L₁.val :=
    𝟙 _ ≫ adjSh.homEquiv (PresheafCotangent.augmentedModule P) L₁ f ≫
      (Stacks.PresheafOfModules.restrictScalarsId (ringCatSheaf B).obj).hom.app L₁.val
  have hL : (sheafifiedAugmentedHomEquivDerivation α r hc L₂ (f ≫ g)).d x =
      m₂.app U (PresheafCotangent.generator P U x) :=
    he₂ m₂ U x
  have hR : (sheafifiedAugmentedHomEquivDerivation α r hc L₁ f).d x =
      m₁.app U (PresheafCotangent.generator P U x) :=
    he₁ m₁ U x
  have hm : m₂ = m₁ ≫ g.val := by
    dsimp only [m₂, m₁]
    rw [Category.id_comp, Category.id_comp, adjSh.homEquiv_naturality_right]
    ext V y
    rfl
  exact hL.trans ((congrArg (fun m => m.app U (PresheafCotangent.generator P U x)) hm).trans
    (congrArg (g.val.app U) hR.symm))

/-- Naturality of the composite `modulePullback` hom → `trivSqZeroExtSheaf` map over `B'`. -/
private theorem pullbackToTrivSqZeroExt_naturality
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (α : A ⟶ R) (d : RingedToposMorphism R B)
    (eDir : ∀ L : SheafOfModules.{w} (ringCatSheaf B),
      Derivation' ((Sheaf.moduleDirectImage d).obj L).val α.hom ≃
        Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
          (R := (ringCatSheaf ((ringedDirectImage d.geometric).obj B)).obj)
          (Functor.whiskerRight
            ((RingedToposMorphism.ringedInverseDirectAdjunction d.geometric).homEquiv R B d.structureMap).hom
            (forget₂ CommRingCat RingCat.{w}))).obj
              (moduleDirectImageOverDirectImageRing d L).val) α.hom)
    (heDir : ∀ L (D : Derivation' ((Sheaf.moduleDirectImage d).obj L).val α.hom)
      (U : Cᵒᵖ) (x : R.obj.obj U), HEq ((eDir L D).d x) (D.d x))
    {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)}
    (f : (Sheaf.modulePullback R B d).obj (sheafDifferentialPair α).1 ⟶ L₁)
    (g : L₁ ⟶ L₂)
    (g' : moduleDirectImageOverDirectImageRing d L₁ ⟶ moduleDirectImageOverDirectImageRing d L₂)
    (hg' : ∀ U (t : (moduleDirectImageOverDirectImageRing d L₁).val.obj U),
      (g'.val.app U).hom t =
      (d.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U t) :
    let rAdj := (RingedToposMorphism.ringedInverseDirectAdjunction d.geometric).homEquiv
      R B d.structureMap
    let adjMod := Sheaf.modulePullbackDirectImageAdjunction R B d
    (derivationEquivTrivSqZeroExt α rAdj (moduleDirectImageOverDirectImageRing d L₂)
      (eDir L₂ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val))).1 =
    (derivationEquivTrivSqZeroExt α rAdj (moduleDirectImageOverDirectImageRing d L₁)
      (eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val))).1 ≫
      trivSqZeroExtSheaf_map ((ringedDirectImage d.geometric).obj B) g' := by
  intro rAdj adjMod
  apply Sheaf.hom_ext; ext U x
  apply TrivSqZeroExt.ext
  · change (TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₂).val.obj U)
          ((eDir L₂ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val)).d x))).fst =
      (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
          TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
            ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x))).fst) +
        TrivSqZeroExt.inr (g'.val.app U (TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
          TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
            ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x))).snd)).fst
    simp only [trivSqZeroExt_fst_inl_add_inr]
  · change (TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
        TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₂).val.obj U)
          ((eDir L₂ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val)).d x))).snd =
      (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
          TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
            ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x))).fst) +
        TrivSqZeroExt.inr (g'.val.app U (TrivSqZeroExt.inl ((rAdj.hom.app U).hom x) +
          TrivSqZeroExt.inr (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
            ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x))).snd)).snd
    simp only [trivSqZeroExt_snd_inl_add_inr]
    have hL2 : HEq ((eDir L₂ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val)).d x)
        (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val).d x) :=
      heDir L₂ _ U x
    have hL1 : HEq ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x)
        (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x) :=
      heDir L₁ _ U x
    have hcomp :
        (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val).d x) =
        (((Sheaf.moduleDirectImage d).map g).val.app U).hom
          (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x) := by
      rw [adjMod.homEquiv_naturality_right]
      rfl
    have hmap := Sheaf.moduleDirectImage_map_app d g U
      (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x)
    have h1 : HEq ((eDir L₂ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₂ (f ≫ g)).val)).d x)
        ((d.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U
            (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x)) :=
      hL2.trans (heq_of_eq (hcomp.trans hmap))
    have h2 : HEq (g'.val.app U (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
          ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x)))
        ((d.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).map g)).hom.app U
            (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x)) := by
      have hg'app := hg' U (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
        ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x))
      have harg : (id (α := (moduleDirectImageOverDirectImageRing d L₁).val.obj U)
          ((eDir L₁ ((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val)).d x) :
            (d.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf B) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj L₁)).obj.obj U) =
          (((sheafDifferentialPair α).2.postcomp (adjMod.homEquiv _ L₁ f).val).d x) :=
        eq_of_heq hL1
      exact heq_of_eq (hg'app.trans (congrArg _ harg))
    exact eq_of_heq (h1.trans h2.symm)

/-- Pulling back the relative differential sheaf `Ω¹_{R/A}` along a ringed-topos morphism
`d : (D, K, B) ⟶ (C, J, R)` yields the sheafified augmented differential module of
`d^* A ⟶ d^* R ⟶ B`. -/
theorem modulePullback_sheafDifferentialPair_iso_augmentedModule
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A R : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (α : A ⟶ R) (d : RingedToposMorphism R B) :
    let α' := (ringedInverseImage d.geometric).map α
    Nonempty ((Sheaf.modulePullback R B d).obj (sheafDifferentialPair α).1 ≅
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk d.structureMap.hom rfl :
            Under.mk α'.hom ⟶ Under.mk (α'.hom ≫ d.structureMap.hom))))) := by
  intro α'
  let M₁ := (Sheaf.modulePullback R B d).obj (sheafDifferentialPair α).1
  let P_aug := Over.mk (Under.homMk d.structureMap.hom rfl :
    Under.mk α'.hom ⟶ Under.mk (α'.hom ≫ d.structureMap.hom))
  let M₂ := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P_aug)
  obtain ⟨eT, hFst, hInl, hMap⟩ := ringedDirectImage_trivSqZeroExtSheaf_exists d
  let adjMod := Sheaf.modulePullbackDirectImageAdjunction R B d
  let adjRing := RingedToposMorphism.ringedInverseDirectAdjunction d.geometric
  let rAdj : R ⟶ (ringedDirectImage d.geometric).obj B :=
    adjRing.homEquiv R B d.structureMap
  choose eDir heDir using fun L => moduleDirectImageDerivationEquiv_exists α d L
  let e123 (L : SheafOfModules.{w} (ringCatSheaf B)) :
      (M₁ ⟶ L) ≃
        { h : R ⟶ trivSqZeroExtSheaf ((ringedDirectImage d.geometric).obj B)
            (moduleDirectImageOverDirectImageRing d L) //
          h ≫ trivSqZeroExtSheaf_fst _ _ = rAdj ∧
          α ≫ h = α ≫ rAdj ≫ trivSqZeroExtSheaf_inl _ _ } :=
    (adjMod.homEquiv _ L).trans
      ((Equiv.ofBijective _ (sheafDifferentialPair_universal α ((Sheaf.moduleDirectImage d).obj L))).trans
        ((eDir L).trans
          (derivationEquivTrivSqZeroExt α rAdj (moduleDirectImageOverDirectImageRing d L))))
  let e45 (L : SheafOfModules.{w} (ringCatSheaf B)) :
      { h : R ⟶ trivSqZeroExtSheaf ((ringedDirectImage d.geometric).obj B)
          (moduleDirectImageOverDirectImageRing d L) //
        h ≫ trivSqZeroExtSheaf_fst _ _ = rAdj ∧
        α ≫ h = α ≫ rAdj ≫ trivSqZeroExtSheaf_inl _ _ } ≃
      { h' : (ringedInverseImage d.geometric).obj R ⟶ trivSqZeroExtSheaf B L //
        h' ≫ trivSqZeroExtSheaf_fst B L = d.structureMap ∧
        α' ≫ h' = α' ≫ d.structureMap ≫ trivSqZeroExtSheaf_inl B L } :=
    { toFun h := ⟨(adjRing.homEquiv R _).symm (h.1 ≫ (eT L).hom),
        by
          apply (adjRing.homEquiv R B).injective
          rw [adjRing.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, hFst L]
          exact h.2.1,
        by
          apply (adjRing.homEquiv A _).injective
          rw [adjRing.homEquiv_naturality_left, Equiv.apply_symm_apply,
            adjRing.homEquiv_naturality_left, adjRing.homEquiv_naturality_right,
            ← Category.assoc, h.2.2, Category.assoc, Category.assoc, hInl L]⟩
      invFun h' := ⟨adjRing.homEquiv R _ h'.1 ≫ (eT L).inv,
        by
          rw [Category.assoc, ← hFst L, ← Category.assoc (eT L).inv, Iso.inv_hom_id,
            Category.id_comp, ← adjRing.homEquiv_naturality_right, h'.2.1],
        by
          rw [← Category.assoc, ← adjRing.homEquiv_naturality_left, h'.2.2,
            adjRing.homEquiv_naturality_left, adjRing.homEquiv_naturality_right,
            Category.assoc, Category.assoc, ← hInl L, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]⟩
      left_inv h := Subtype.ext (by simp)
      right_inv h' := Subtype.ext (by
        apply (adjRing.homEquiv R _).injective
        simp) }
  let e67 (L : SheafOfModules.{w} (ringCatSheaf B)) :
      { h' : (ringedInverseImage d.geometric).obj R ⟶ trivSqZeroExtSheaf B L //
        h' ≫ trivSqZeroExtSheaf_fst B L = d.structureMap ∧
        α' ≫ h' = α' ≫ d.structureMap ≫ trivSqZeroExtSheaf_inl B L } ≃
      (M₂ ⟶ L) :=
    (derivationEquivTrivSqZeroExt α' d.structureMap L).symm.trans
      (sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L).symm
  let eL (L : SheafOfModules.{w} (ringCatSheaf B)) : (M₁ ⟶ L) ≃ (M₂ ⟶ L) :=
    (e123 L).trans ((e45 L).trans (e67 L))
  have hnat : ∀ {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)} (f : M₁ ⟶ L₁) (g : L₁ ⟶ L₂),
      eL L₂ (f ≫ g) = eL L₁ f ≫ g := by
    intro L₁ L₂ f g
    apply (sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₂).injective
    apply (derivationEquivTrivSqZeroExt α' d.structureMap L₂).injective
    apply Subtype.ext
    apply (adjRing.homEquiv R _).injective
    have hRHS_tsze :
        (derivationEquivTrivSqZeroExt α' d.structureMap L₂
          (sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₂ (eL L₁ f ≫ g))).1 =
        (derivationEquivTrivSqZeroExt α' d.structureMap L₁
          (sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₁ (eL L₁ f))).1 ≫
          trivSqZeroExtSheaf_map B g := by
      apply Sheaf.hom_ext; ext U x
      apply TrivSqZeroExt.ext
      · change (TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
            TrivSqZeroExt.inr (id (α := L₂.val.obj U)
              ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₂ (eL L₁ f ≫ g)).d x))).fst =
          (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj U)
                ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₁ (eL L₁ f)).d x))).fst) +
            TrivSqZeroExt.inr (g.val.app U (TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj U)
                ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₁ (eL L₁ f)).d x))).snd)).fst
        simp only [trivSqZeroExt_fst_inl_add_inr]
      · change (TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
            TrivSqZeroExt.inr (id (α := L₂.val.obj U)
              ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₂ (eL L₁ f ≫ g)).d x))).snd =
          (TrivSqZeroExt.inl ((TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj U)
                ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₁ (eL L₁ f)).d x))).fst) +
            TrivSqZeroExt.inr (g.val.app U (TrivSqZeroExt.inl ((d.structureMap.hom.app U).hom x) +
              TrivSqZeroExt.inr (id (α := L₁.val.obj U)
                ((sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L₁ (eL L₁ f)).d x))).snd)).snd
        simp only [trivSqZeroExt_snd_inl_add_inr]
        exact sheafifiedAugmentedHomEquivDerivation_comp α' d.structureMap rfl (eL L₁ f) g U x
    rw [hRHS_tsze, adjRing.homEquiv_naturality_right]
    have hL_cancel : ∀ (L : SheafOfModules.{w} (ringCatSheaf B)) (k : M₁ ⟶ L),
        adjRing.homEquiv R _
          (derivationEquivTrivSqZeroExt α' d.structureMap L
            (sheafifiedAugmentedHomEquivDerivation α' d.structureMap rfl L (eL L k))).1 =
        (e123 L k).1 ≫ (eT L).hom := by
      intro L k
      dsimp only [eL, e67, Equiv.trans_apply]
      simp only [Equiv.apply_symm_apply]
      exact Equiv.apply_symm_apply (adjRing.homEquiv R _) _
    rw [hL_cancel L₂ (f ≫ g), hL_cancel L₁ f, Category.assoc, ← hMap g]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    apply congrArg (· ≫ (eT L₂).hom)
    exact pullbackToTrivSqZeroExt_naturality α d eDir heDir f g _ (fun _ _ => rfl)
  let hom : M₁ ⟶ M₂ := (eL M₂).symm (𝟙 M₂)
  let inv : M₂ ⟶ M₁ := eL M₁ (𝟙 M₁)
  refine ⟨{ hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
  · apply (eL M₁).injective
    rw [hnat hom inv, Equiv.apply_symm_apply, Category.id_comp]
  · rw [← hnat (𝟙 M₁) hom, Category.id_comp, Equiv.apply_symm_apply]

/-- Changing the base map of `augmentedModule` along an isomorphism `iso : A₁ ≅ A₂` induces an
isomorphism of the sheafified augmented differential modules. -/
private theorem augmentedModule_sheafification_changeBase_iso
    {D : Type w} [SmallCategory.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A₁ A₂ S B : Sheaf K CommRingCat.{w}}
    (α₁ : A₁ ⟶ S) (α₂ : A₂ ⟶ S) (r : S ⟶ B)
    (iso : A₁ ≅ A₂) (hα : α₁ = iso.hom ≫ α₂)
    {c₁ : A₁.obj ⟶ B.obj} {c₂ : A₂.obj ⟶ B.obj}
    (hc₁ : α₁.hom ≫ r.hom = c₁) (hc₂ : α₂.hom ≫ r.hom = c₂) :
    Nonempty ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk r.hom hc₁ : Under.mk α₁.hom ⟶ Under.mk c₁))) ≅
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk r.hom hc₂ : Under.mk α₂.hom ⟶ Under.mk c₂)))) := by
  let P₁ := Over.mk (Under.homMk r.hom hc₁ : Under.mk α₁.hom ⟶ Under.mk c₁)
  let P₂ := Over.mk (Under.homMk r.hom hc₂ : Under.mk α₂.hom ⟶ Under.mk c₂)
  let N₁ := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P₁)
  let N₂ := (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P₂)
  let eDer (L : SheafOfModules.{w} (ringCatSheaf B)) :
      Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 D) (R := (ringCatSheaf B).obj)
          (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).obj L.val) α₁.hom ≃
      Derivation' ((PresheafOfModules.pushforward.{w} (F := 𝟭 D) (R := (ringCatSheaf B).obj)
          (Functor.whiskerRight r.hom (forget₂ CommRingCat RingCat.{w}))).obj L.val) α₂.hom :=
    { toFun D :=
        { d := D.d
          d_mul := D.d_mul
          d_app {U} a := by
            have h1 := D.d_app ((iso.inv.hom.app U).hom a)
            have h2 : (α₁.hom.app U).hom ((iso.inv.hom.app U).hom a) = (α₂.hom.app U).hom a := by
              rw [hα]
              have hinv : (iso.hom.hom.app U).hom ((iso.inv.hom.app U).hom a) = a :=
                ConcreteCategory.congr_hom (congrArg (fun m : A₂ ⟶ A₂ => m.hom.app U) iso.inv_hom_id) a
              exact congrArg (α₂.hom.app U).hom hinv
            rw [← h2]; exact h1
          d_map := D.d_map }
      invFun D :=
        { d := D.d
          d_mul := D.d_mul
          d_app {U} a := by
            rw [hα]
            exact D.d_app ((iso.hom.hom.app U).hom a)
          d_map := D.d_map }
      left_inv _ := rfl
      right_inv _ := rfl }
  let eL (L : SheafOfModules.{w} (ringCatSheaf B)) : (N₁ ⟶ L) ≃ (N₂ ⟶ L) :=
    (sheafifiedAugmentedHomEquivDerivation α₁ r hc₁ L).trans
      ((eDer L).trans (sheafifiedAugmentedHomEquivDerivation α₂ r hc₂ L).symm)
  have hnat : ∀ {L₁ L₂ : SheafOfModules.{w} (ringCatSheaf B)} (f : N₁ ⟶ L₁) (g : L₁ ⟶ L₂),
      eL L₂ (f ≫ g) = eL L₁ f ≫ g := by
    intro L₁ L₂ f g
    apply (sheafifiedAugmentedHomEquivDerivation α₂ r hc₂ L₂).injective
    ext U x
    change (sheafifiedAugmentedHomEquivDerivation α₂ r hc₂ L₂ (eL L₂ (f ≫ g))).d x =
      (sheafifiedAugmentedHomEquivDerivation α₂ r hc₂ L₂ (eL L₁ f ≫ g)).d x
    rw [sheafifiedAugmentedHomEquivDerivation_comp α₂ r hc₂ (eL L₁ f) g U x]
    have hcancel : ∀ (L : SheafOfModules.{w} (ringCatSheaf B)) (k : N₁ ⟶ L),
        (sheafifiedAugmentedHomEquivDerivation α₂ r hc₂ L (eL L k)).d x =
        (sheafifiedAugmentedHomEquivDerivation α₁ r hc₁ L k).d x := by
      intro L k
      dsimp only [eL, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hcancel L₂ (f ≫ g), hcancel L₁ f]
    exact sheafifiedAugmentedHomEquivDerivation_comp α₁ r hc₁ f g U x
  refine ⟨{ hom := (eL N₂).symm (𝟙 N₂)
            inv := eL N₁ (𝟙 N₁)
            hom_inv_id := by
              apply (eL N₁).injective
              rw [hnat, Equiv.apply_symm_apply, Category.id_comp]
            inv_hom_id := by
              rw [← hnat (𝟙 N₁), Category.id_comp, Equiv.apply_symm_apply] }⟩

/-- For a ringed-topos retraction `(p, d, e)` with induced section `i : B ⟶ d^* R`, the
split-correction module in `cotangentCochainWithSplitCorrection` is isomorphic to
`modulePullback R B d` of the relative differential sheaf `(sheafDifferentialPair p.structureMap).1`. -/
theorem splitCorrectionModule_iso_modulePullback
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B : Sheaf K CommRingCat.{w}} {R : Sheaf J CommRingCat.{w}}
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B)) :
    let i := structureSheafSectionOfRingedRetraction p d e
    Nonempty ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk d.structureMap.hom (congrArg (fun k : B ⟶ B => k.hom) i.property) :
            Under.mk i.val.hom ⟶ Under.mk (𝟙 B.obj)))) ≅
      (Sheaf.modulePullback R B d).obj (sheafDifferentialPair p.structureMap).1) := by
  intro i
  obtain ⟨e1⟩ := modulePullback_sheafDifferentialPair_iso_augmentedModule p.structureMap d
  let α' := (ringedInverseImage d.geometric).map p.structureMap
  let isoB : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p.geometric).obj B) :=
    ((RingedToposMorphism.inverseImageIdentityComparison K).app B).symm ≪≫
      ((RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app B).symm ≪≫
      (RingedToposMorphism.inverseImageCompositionComparison p.geometric d.geometric).app B
  have hi_eq : i.val = isoB.hom ≫ α' := by
    rw [structureSheafSectionOfRingedRetraction_fst]
    simp only [isoB, α', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rfl
  obtain ⟨e12⟩ := augmentedModule_sheafification_changeBase_iso i.val α' d.structureMap isoB hi_eq
    (congrArg (fun k : B ⟶ B => k.hom) i.property) rfl
  exact ⟨e12 ≪≫ e1.symm⟩

end HodgeAtoms.Stack
