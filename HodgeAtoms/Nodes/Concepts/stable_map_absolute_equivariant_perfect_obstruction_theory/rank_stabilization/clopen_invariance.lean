module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Connected.Clopen

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

/-- Two sections of a morphism with geometrically connected fibres meet the same open and closed
subsets, point by point on the base. -/
theorem clopen_mem_iff_of_sections {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyConnected f]
    (O : X.Opens) (hO : IsClosed (O : Set X)) (s t : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (ht : t ≫ f = 𝟙 Y)
    (y : Y) : s y ∈ O ↔ t y ∈ O := by
  let g : Spec (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y
  let F : Scheme.{u} := Limits.pullback f g
  have : ConnectedSpace F :=
    (GeometricallyConnected.geometrically_connectedSpace (f := f)) g
      (Limits.pullback.fst f g) (Limits.pullback.snd f g) (IsPullback.of_hasPullback f g)
  let C : Set F := (Limits.pullback.fst f g) ⁻¹' (O : Set X)
  have hC : IsClopen C :=
    ⟨hO.preimage (Limits.pullback.fst f g).continuous,
      O.isOpen.preimage (Limits.pullback.fst f g).continuous⟩
  obtain ⟨ξ⟩ : Nonempty (Spec (Y.residueField y)) := inferInstance
  have key : ∀ r : Y ⟶ X, r ≫ f = 𝟙 Y → ∃ w : F, Limits.pullback.fst f g w = r y := by
    intro r hr
    let l : Spec (Y.residueField y) ⟶ F := Limits.pullback.lift (g ≫ r) (𝟙 _) (by
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp])
    refine ⟨l ξ, ?_⟩
    rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst, Scheme.Hom.comp_apply]
    exact congrArg r (Y.fromSpecResidueField_apply y ξ)
  obtain ⟨a, ha⟩ := key s hs
  obtain ⟨b, hb⟩ := key t ht
  rw [← ha, ← hb]
  change a ∈ C ↔ b ∈ C
  rcases isClopen_iff.mp hC with h | h
  · rw [h]; exact Iff.rfl
  · rw [h]; exact ⟨fun _ => trivial, fun _ => trivial⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every piece of a finite clopen partition is preserved by any action of a group scheme with
geometrically connected fibres. -/
theorem connectedGroup_piece_invariant
    {S : Scheme.{u}} (G : Over S) [GrpObj G] [GeometricallyConnected G.hom] {M : StackOver S}
    (act : DmStackGroupAction (G := G) M.X M.toBase)
    {k : ℕ} (part : ConePresentationPartition M (Fin k)) (i : Fin k) (V : Scheme.{u})
    (y : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj ⟨op V⟩) :
    (part.piece i).objects.prop ⟨op V⟩
        (((groupSchemeActionProjectionPseudofunctor G M).app ⟨op V⟩).toFunctor.obj y) ↔
      (part.piece i).objects.prop ⟨op V⟩ ((act.smul.app ⟨op V⟩).toFunctor.obj y) := by
  let P := (groupSchemeActionProduct G M).X
  have := (part.piece i).isClosedUnderIsomorphisms
  let x : M.X.toSchPseudofunctor.obj ⟨op V⟩ := y.snd
  let b : V ⟶ S := ((M.toBase.app ⟨op V⟩).toFunctor.obj x).down.as
  have hy : y.fst.down.as ≫ G.hom = b := Discrete.eq_of_hom y.iso.hom
  let Z : Scheme.{u} := Limits.pullback G.hom b
  let π : Z ⟶ V := Limits.pullback.snd G.hom b
  let xZ : M.X.toSchPseudofunctor.obj ⟨op Z⟩ :=
    (M.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj x
  have hb : ((M.toBase.app ⟨op Z⟩).toFunctor.obj xZ).down.as = π ≫ b := by
    have hnat : (M.toBase.app ⟨op Z⟩).toFunctor.obj xZ ≅
        ((schemeStack S).toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
          ((M.toBase.app ⟨op V⟩).toFunctor.obj x) :=
      ((Cat.Hom.toNatIso (M.toBase.naturality π.op.toLoc)).app x)
    first
      | exact Discrete.eq_of_hom hnat.hom
      | exact Discrete.eq_of_hom hnat.hom.down
      | exact (show Discrete.Hom _ _ from hnat.hom).eq
  have hd : ∀ {α : Type u} {a b : α} (f g : Discrete.Hom a b), f = g := by
    rintro α a b ⟨⟩ ⟨⟩
    rfl
  have hZ : Limits.pullback.fst G.hom b ≫ G.hom = π ≫ b := Limits.pullback.condition
  let yZ : P.toSchPseudofunctor.obj ⟨op Z⟩ :=
    { fst := ULift.up (Discrete.mk (Limits.pullback.fst G.hom b))
      snd := xZ
      iso :=
        { hom := Discrete.eqToHom (hZ.trans hb.symm)
          inv := Discrete.eqToHom (hb.trans hZ.symm)
          hom_inv_id := by rfl
          inv_hom_id := by rfl } }
  obtain ⟨O, hO, hOiff⟩ :=
    part.exists_clopen_mem_iff i Z ((act.smul.app ⟨op Z⟩).toFunctor.obj yZ)
  have key : ∀ (s : V ⟶ Z) (_ : s ≫ π = 𝟙 V) (z : P.toSchPseudofunctor.obj ⟨op V⟩)
      (_ : s ≫ Limits.pullback.fst G.hom b = z.fst.down.as) (_ : Nonempty (x ≅ z.snd)),
      (part.piece i).objects.prop ⟨op V⟩ ((act.smul.app ⟨op V⟩).toFunctor.obj z) ↔
        ∀ v : V, s v ∈ O := by
    rintro s hs z hfst ⟨e⟩
    have hsnd : ((P.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj yZ).snd ≅ z.snd :=
      ((Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapComp π.op.toLoc s.op.toLoc)).app x).symm ≪≫
        eqToIso (congrArg (fun r : V ⟶ V =>
          (M.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) hs) ≪≫
        (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapId ⟨op V⟩)).app x ≪≫ e
    let i₀ : (P.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj yZ ≅ z :=
      { hom := { fst := Discrete.eqToHom hfst, snd := hsnd.hom, w := hd _ _ }
        inv := { fst := Discrete.eqToHom hfst.symm, snd := hsnd.inv, w := hd _ _ }
        hom_inv_id := CategoricalPullback.hom_ext (hd _ _) hsnd.hom_inv_id
        inv_hom_id := CategoricalPullback.hom_ext (hd _ _) hsnd.inv_hom_id }
    rw [← hOiff V s]
    exact ((part.piece i).objects.prop ⟨op V⟩).prop_iff_of_iso
      ((act.smul.app ⟨op V⟩).toFunctor.mapIso i₀.symm ≪≫
        (Cat.Hom.toNatIso (act.smul.naturality s.op.toLoc)).app yZ)
  let s : V ⟶ Z := Limits.pullback.lift y.fst.down.as (𝟙 V) (by rw [hy, Category.id_comp])
  have hs : s ≫ π = 𝟙 V := Limits.pullback.lift_snd _ _ _
  let t : V ⟶ Z := Limits.pullback.lift (b ≫ (η[G]).left) (𝟙 V) (by
    rw [Category.assoc, Over.w, Category.id_comp]
    exact Category.comp_id b)
  have ht : t ≫ π = 𝟙 V := Limits.pullback.lift_snd _ _ _
  let z : P.toSchPseudofunctor.obj ⟨op V⟩ := (act.unitMap.app ⟨op V⟩).toFunctor.obj x
  have hz₁ : z.fst.down.as = b ≫ (η[G]).left :=
    congrArg (fun F : StackInGroupoids.Hom M.X (schemeStack G.left) =>
      ((F.app ⟨op V⟩).toFunctor.obj x).down.as) act.unitMap_fst
  have hz₂ : z.snd = x :=
    congrArg (fun F : StackInGroupoids.Hom M.X M.X => (F.app ⟨op V⟩).toFunctor.obj x) act.unitMap_snd
  have hz₃ : (act.smul.app ⟨op V⟩).toFunctor.obj z = x :=
    congrArg (fun F : StackInGroupoids.Hom M.X M.X => (F.app ⟨op V⟩).toFunctor.obj x) act.one_smul
  have h₁ := key s hs y (Limits.pullback.lift_fst _ _ _) ⟨Iso.refl _⟩
  have h₂ := key t ht z ((Limits.pullback.lift_fst _ _ _).trans hz₁.symm) ⟨eqToIso hz₂.symm⟩
  rw [hz₃] at h₂
  change (part.piece i).objects.prop ⟨op V⟩ x ↔ _
  rw [h₁, h₂]
  exact forall_congr' fun v => clopen_mem_iff_of_sections π O hO t s ht hs v

end HodgeAtoms
