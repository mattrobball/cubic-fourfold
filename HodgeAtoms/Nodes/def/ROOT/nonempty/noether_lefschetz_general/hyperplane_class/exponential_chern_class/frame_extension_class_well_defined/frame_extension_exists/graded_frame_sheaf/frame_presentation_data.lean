module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_relation_degree_zero
public import TauCeti.CategoryTheory.Sites.Units
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms.Proposed

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- The canonical per-open frame-change quotient groups, their restriction homomorphisms,
the unit and degree homomorphisms, and the canonical class of every local frame. The
`Prefunctor` stores only object and map data; its identity and composition laws are separate
propositions. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_presentation_data"]
noncomputable def framePresentationData :
    Σ P : Prefunctor (Opens Y)ᵒᵖ AddCommGrpCat,
      (∀ U : Opens Y, ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U) →+ P.obj (op U)) ×
      (∀ U : Opens Y, P.obj (op U) →+ ULift.{0} ℤ) ×
      (∀ U : Opens Y, LocalFrame d Y E U → P.obj (op U)) := by
  let G := fun (U : Opens Y) =>
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U) × FreeAddCommGroup (LocalFrame d Y E U)
  let R := fun (U : Opens Y) =>
    AddSubgroup.closure
      { z : G U |
          ∃ (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U))
            (s t : LocalFrame d Y E U),
              (∀ x : U,
                t.toSection x = (((Additive.toMul u :
                  ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ).val x) • s.toSection x)) ∧
              z = (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of s) }
  let Q := fun (U : Opens Y) => G U ⧸ R U
  let P : Prefunctor (Opens Y)ᵒᵖ AddCommGrpCat := {
    obj := fun U => AddCommGrpCat.of (Q (Opposite.unop U))
    map := fun {A B} f => AddCommGrpCat.ofHom <| by
      let U := Opposite.unop A
      let V := Opposite.unop B
      let h : V ≤ U := CategoryTheory.leOfHom f.unop
      let restrictFrame : LocalFrame d Y E U → LocalFrame d Y E V := fun s =>
        LocalFrame.mk (fun x => s.toSection (Opens.inclusion h x)) (by
          let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
          exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
            have hxV : x ∈ V := hx
            have hxU : x ∈ U := h hxV
            simp only [hxV, hxU, ↓reduceDIte])
      let raw : G U →+ G V := {
        toFun := fun z => ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.map (homOfLE h).op).hom z.1,
          FreeAddCommGroup.map restrictFrame z.2)
        map_zero' := Prod.ext (map_zero _) (map_zero _)
        map_add' := by
          intro x y
          apply Prod.ext
          · exact map_add (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.map (homOfLE h).op).hom x.1 y.1
          · exact map_add (FreeAddCommGroup.map restrictFrame) x.2 y.2 }
      let qV := QuotientAddGroup.mk' (R V)
      let φ := qV.comp raw
      exact QuotientAddGroup.lift (R U) φ (by
        refine (AddSubgroup.closure_le (φ.ker)).2 ?_
        intro z hz
        rcases hz with ⟨u, s, t, hframe, rfl⟩
        let v := (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.map (homOfLE h).op).hom u
        have hunit_map := CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
          (J := Opens.grothendieckTopology (TopCat.of Y))
          (F := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) (i := (homOfLE h).op) u
        have hunit_eval : ∀ x : V,
            (((Additive.toMul v :
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val x)) =
            (((Additive.toMul u :
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ).val
                (Opens.inclusion h x))) := by
          intro x
          dsimp only [v]
          erw [hunit_map]
          rfl
        have hframeV : ∀ x : V,
            (restrictFrame t).1 x =
              (((Additive.toMul v :
                ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val x) •
                (restrictFrame s).1 x) := by
          intro x
          rw [hunit_eval x]
          exact hframe (Opens.inclusion h x)
        change raw (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of s) ∈ qV.ker
        rw [QuotientAddGroup.ker_mk']
        have hraw : raw (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of s) =
            (-v, FreeAddCommGroup.of (restrictFrame t) - FreeAddCommGroup.of (restrictFrame s)) := by
          apply Prod.ext
          · rfl
          · change FreeAddCommGroup.map restrictFrame
              (FreeAddCommGroup.of t - FreeAddCommGroup.of s) = _
            simp
        rw [hraw]
        exact AddSubgroup.subset_closure ⟨v, restrictFrame s, restrictFrame t, hframeV, rfl⟩) }
  let unitMap : ∀ U : Opens Y, ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U) →+ P.obj (op U) :=
    fun U => by
      exact (QuotientAddGroup.mk' (R U)).comp {
        toFun := fun u => (u, 0)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let degreeMap : ∀ U : Opens Y, P.obj (op U) →+ ULift.{0} ℤ := fun U => by
    let ε : FreeAddCommGroup (LocalFrame d Y E U) →+ ℤ :=
      FreeAddCommGroup.lift (fun _ => (1 : ℤ))
    let q : G U →+ ℤ := ε.comp {
      toFun := Prod.snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    have hrel : R U ≤ q.ker := by
      have hq : q = (FreeAddCommGroup.degree (LocalFrame d Y E U)).comp
          (AddMonoidHom.snd _ (FreeAddCommGroup (LocalFrame d Y E U))) := by
        apply AddMonoidHom.ext
        rintro ⟨u, x⟩
        simp only [q, ε, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          FreeAddCommGroup.lift_const_apply, zsmul_eq_mul, mul_one, Int.cast_id]
        rfl
      rw [hq]
      exact private_decl% (HodgeAtoms.frameRelationDegreeZero (d := d) (Y := Y) (E := E) U)
    let qbar := QuotientAddGroup.lift (R U) q hrel
    exact {
      toFun := fun z => ⟨qbar z⟩
      map_zero' := by apply ULift.ext; simp
      map_add' := by intro a b; apply ULift.ext; simp }
  let frameClass : ∀ U : Opens Y, LocalFrame d Y E U → P.obj (op U) := fun U s =>
    QuotientAddGroup.mk' (R U) (0, FreeAddCommGroup.of s)
  exact ⟨P, unitMap, degreeMap, frameClass⟩

/-- Identity restriction for the canonical quotient assignment in `framePresentationData`.
This is a separate proposition owner: it states the identity law for the actual quotient
restriction maps, rather than assuming it as data in the presentation. -/
@[blueprint "change.63ff2dd65b9a85c2b4e9cbf7"]
theorem framePresentationRestrictionIdentity :
    ∀ U : Opens Y,
      (framePresentationData d Y E).1.map (𝟙 (op U)) =
        𝟙 ((framePresentationData d Y E).1.obj (op U)) := by
  intro U
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H a =>
      rcases a with ⟨u, F⟩
      dsimp only [framePresentationData]
      rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_id]
      erw [QuotientAddGroup.lift_mk']
      simp only [AddMonoidHom.comp_apply]
      apply congrArg (QuotientAddGroup.mk' _)
      apply Prod.ext
      · rfl
      · let h : U ≤ U := CategoryTheory.leOfHom (𝟙 (op U)).unop
        let restrictFrame : LocalFrame d Y E U → LocalFrame d Y E U := fun s =>
          LocalFrame.mk (fun x => s.toSection (Opens.inclusion h x)) (by
            let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
            exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
              have hxU : x ∈ U := hx
              simp only [hxU, ↓reduceDIte])
        have hrestrict : restrictFrame = id := by
          funext s
          apply LocalFrame.ext
          funext x
          rfl
        change FreeAddCommGroup.map restrictFrame F = F
        induction F using FreeAddCommGroup.induction_on with
        | zero => simp
        | of s => simp [hrestrict, FreeAddCommGroup.map_id]
        | neg s ih =>
            rw [hrestrict, FreeAddCommGroup.map_id]
            rfl
        | add s t hs ht =>
            rw [hrestrict, FreeAddCommGroup.map_id]
            rfl

/-- Composition law for the actual quotient restriction maps in `framePresentationData`. -/
@[blueprint "change.c67c9ae2df83548a9e35df45"]
theorem framePresentationRestrictionComposition :
    ∀ {U V W : Opens Y} (f : op U ⟶ op V) (g : op V ⟶ op W),
      (framePresentationData d Y E).1.map (f ≫ g) =
        (framePresentationData d Y E).1.map f ≫
          (framePresentationData d Y E).1.map g := by
  intro U V W f g
  ext z
  induction z using QuotientAddGroup.induction_on with
  | H a =>
      rcases a with ⟨u, F⟩
      dsimp only [framePresentationData]
      rw [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp]
      erw [QuotientAddGroup.lift_mk']
      simp only [AddMonoidHom.comp_apply]
      let hUV : V ≤ U := CategoryTheory.leOfHom f.unop
      let hVW : W ≤ V := CategoryTheory.leOfHom g.unop
      let hUW : W ≤ U := CategoryTheory.leOfHom (f ≫ g).unop
      apply congrArg (QuotientAddGroup.mk' _)
      apply Prod.ext
      · let unitPresheaf :=
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj
        have hUW' : (homOfLE hUW).op = f ≫ g := Subsingleton.elim _ _
        have hUV' : (homOfLE hUV).op = f := Subsingleton.elim _ _
        have hVW' : (homOfLE hVW).op = g := Subsingleton.elim _ _
        change (unitPresheaf.map (homOfLE hUW).op).hom u =
          (unitPresheaf.map (homOfLE hVW).op).hom
            ((unitPresheaf.map (homOfLE hUV).op).hom u)
        rw [hUW', hVW', hUV', Functor.map_comp]
        simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
      ·
        let restrictFrame : ∀ {A B : Opens Y}, (h : B ≤ A) →
            LocalFrame d Y E A → LocalFrame d Y E B := fun {A B} h s =>
          LocalFrame.mk (fun x => s.toSection (Opens.inclusion h x)) (by
            let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
            exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
              have hxB : x ∈ B := hx
              have hxA : x ∈ A := h hxB
              simp only [hxB, hxA, ↓reduceDIte])
        have hrestrict : restrictFrame hUW = restrictFrame hVW ∘ restrictFrame hUV := by
          funext s
          apply LocalFrame.ext
          funext x
          rfl
        change FreeAddCommGroup.map (restrictFrame hUW) F =
          FreeAddCommGroup.map (restrictFrame hVW)
            (FreeAddCommGroup.map (restrictFrame hUV) F)
        rw [hrestrict, FreeAddCommGroup.map_comp_apply]

/-- The actual pointwise unit maps commute with the canonical quotient restrictions. -/
@[blueprint "change.1044584acee6d3692e31d4c4"]
theorem framePresentationUnitNaturality :
    ∀ {U V : Opens Y} (f : op U ⟶ op V)
      (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U)),
      ((framePresentationData d Y E).1.map f).hom
          ((framePresentationData d Y E).2.1 U u) =
        (framePresentationData d Y E).2.1 V
          ((((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.map f).hom u) := by
  intro U V f u
  rfl

/-- The actual pointwise degree maps commute with quotient restriction and the identity
restriction of the constant `ULift ℤ` coefficient presheaf. -/
@[blueprint "change.4f5762728838ea3f559e49db"]
theorem framePresentationDegreeNaturality :
    ∀ {U V : Opens Y} (f : op U ⟶ op V)
      (z : (framePresentationData d Y E).1.obj (op U)),
      (framePresentationData d Y E).2.2.1 V
          (((framePresentationData d Y E).1.map f).hom z) =
        (framePresentationData d Y E).2.2.1 U z := by
  intro U V f z
  let P := (framePresentationData d Y E).1
  let G : ∀ T : Opens Y, Type := fun T =>
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op T) ×
      FreeAddCommGroup (LocalFrame d Y E T)
  let mkU : G U →+ P.obj (op U) := QuotientAddGroup.mk' _
  let restrict : P.obj (op U) →+ P.obj (op V) := (P.map f).hom
  let degreeU : P.obj (op U) →+ ULift.{0} ℤ := (framePresentationData d Y E).2.2.1 U
  let degreeV : P.obj (op V) →+ ULift.{0} ℤ := (framePresentationData d Y E).2.2.1 V
  let lhs : G U →+ ULift.{0} ℤ := degreeV.comp (restrict.comp mkU)
  let rhs : G U →+ ULift.{0} ℤ := degreeU.comp mkU
  have h : lhs = rhs := by
    apply AddMonoidHom.ext
    intro a
    rcases a with ⟨u, F⟩
    induction F using FreeAddCommGroup.induction_on generalizing u with
    | zero =>
        rfl
    | of s =>
        rfl
    | neg x ih =>
        have hp : (u, -(FreeAddCommGroup.of x)) =
            -(-u, FreeAddCommGroup.of x) := by
          ext
          · exact (neg_neg u).symm
          · rfl
        rw [hp, map_neg, map_neg, ih (-u)]
    | add x y hx hy =>
        have hp : (u, x + y) = (u, x) + (0, y) := by
          ext
          · exact (add_zero u).symm
          · rfl
        rw [hp, map_add, map_add, hx u, hy 0]
  induction z using QuotientAddGroup.induction_on with
  | H a =>
      rcases a with ⟨u, F⟩
      change lhs (u, F) = rhs (u, F)
      exact congrArg (fun g : G U →+ ULift.{0} ℤ => g (u, F)) h

/-- The canonical pointwise quotient unit map is annihilated by the canonical augmentation
degree map. This is the zero-composite law needed before sheafification. -/
@[blueprint "change.27d043eee0089bba52f294c6"]
theorem framePresentationUnitDegreeZero :
    ∀ U : Opens Y, ∀ u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op U),
      (framePresentationData d Y E).2.2.1 U
        ((framePresentationData d Y E).2.1 U u) = 0 := by
  intro U u
  rfl

end HodgeAtoms.Proposed

end
