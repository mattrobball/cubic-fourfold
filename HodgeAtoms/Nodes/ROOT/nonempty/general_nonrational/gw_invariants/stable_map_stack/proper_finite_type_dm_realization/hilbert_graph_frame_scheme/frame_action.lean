module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.p1_degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.p1_degree_two

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "CSch" => Over (Spec (CommRingCat.of ℂ))

/-- The represented left action realizes inverse frame change and has free central-scalar
action. Stabilizers are identified with automorphism groups of the underlying stable maps
and are finite at geometric points. Over the projective line, the degree-one identity
example has a free and transitive action, and the degree-two example has a nontrivial
complex-point stabilizer. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action"]
theorem frameAction_exists :
    let GLC := fun r => (TauCeti.GeneralLinear.groupScheme ℂ r).X
    let HAmple := fun (Y : CSch) (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) =>
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
        letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
        IsVeryAmple K (Limits.pullback Y.hom s)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
            (Limits.pullback.fst Y.hom s)).obj H)
    (∀ (Y : CSch) (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
      (hH : HAmple Y H) (n d : ℕ) (hd : 3 ≤ 3 * d + n)
      (pol : Stack.StableMapPolarizationData Y H hH n d hd)
      (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol),
      let transport := fun (S : CSch) (u v : Stack.MarkedMapObject Y.hom S.hom n)
          (b : u ≅ v) =>
        let f := b.inv.iso.hom.hom
        let c := f.curve.hom
        have h_base : c ≫ u.of.obj.curve.toBase = v.of.obj.curve.toBase :=
          f.curve.hom_comp_toBase
        have h_pb : IsPullback c v.of.obj.curve.toBase u.of.obj.curve.toBase
            (CommaMorphism.left (𝟙 S)) := by
          let e := (ObjectProperty.ι _).mapIso b.inv.iso
          have : IsIso f := e.isIso_hom
          have : IsIso c := by dsimp [c]; infer_instance
          apply IsPullback.of_horiz_isIso
          exact ⟨by simpa using h_base⟩
        have h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
            CommaMorphism.left (𝟙 S) ≫ u.of.obj.curve.marking i := by
          simp [c]
        have h_map : c ≫ (u.of.obj.map ≫ Limits.pullback.fst _ _) =
            v.of.obj.map ≫ Limits.pullback.fst _ _ := by
          simp [c]
        (Scheme.Modules.pushforward u.of.obj.curve.toBase).map
          ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app (pol.sheaf S u).obj ≫
            (Scheme.Modules.pushforward c).map
              (pol.pullbackIso (𝟙 S) v u c h_pb h_mark h_map).hom.hom) ≫
          (Scheme.Modules.pushforwardComp c u.of.obj.curve.toBase).hom.app
            (pol.sheaf S v).obj ≫
          (Scheme.Modules.pushforwardCongr h_base).hom.app (pol.sheaf S v).obj
      ∃ F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
        Y H hH n d hd pol D,
        (∀ (S : CSch) (g : S ⟶ GLC (3 * d + n - 1)) (p : S ⟶ D.P),
          F.act S g p = lift g p ≫ F.isModObjAction.smul) ∧
        (∀ (S : CSch) (p : S ⟶ D.P)
          (s : S ⟶ (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ).X),
          let scalar := (TauCeti.DiagonalizableGroup.diagonalGroupSchemeHom (R := ℂ)
            TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
            (Pi.basisFun ℂ (Fin (3 * d + n - 1)))
            (fun _ => ULift.up (Multiplicative.ofAdd 1))).hom.hom
          F.act S (s ≫ scalar) p = p → s = 1) ∧
        (∀ (S : CSch) (p : S ⟶ D.P),
          let ξ := D.pullbackObj S p
          let φ := D.pullbackFrame S p
          ∃ ρ : Aut ξ →* (S ⟶ GLC (3 * d + n - 1)),
            Function.Injective ρ ∧
            (∀ a : Aut ξ,
              (F.glAut S (ρ a)).hom =
                φ.hom ≫ transport S ξ ξ a.asIso ≫ φ.inv) ∧
            ∀ g : S ⟶ GLC (3 * d + n - 1),
              F.act S g p = p ↔ g ∈ MonoidHom.range ρ) ∧
        (∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K],
          let S : CSch := (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of ℂ))
          ∀ (p : S ⟶ D.P),
            Finite {g : S ⟶ GLC (3 * d + n - 1) //
              F.act S g p = p})) ∧
    (let Y := (standardProjectiveO1 1).1
     let H := (standardProjectiveO1 1).2
     ∃ (hH : HAmple Y H)
       (pol : Stack.StableMapPolarizationData Y H hH 0 1 (by decide))
       (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH 0 1 (by decide) pol)
       (F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
         Y H hH 0 1 (by decide) pol D),
       (∀ (S : CSch) (g : S ⟶ GLC 2) (p : S ⟶ D.P),
         F.act S g p = lift g p ≫ F.isModObjAction.smul) ∧
       ∃ (p : (𝟙_ CSch) ⟶ D.P) (e : D.P ≅ GLC 2),
         IsIso ((D.pullbackObj (𝟙_ CSch) p).of.obj.map) ∧
         p ≫ e.hom = 1 ∧
         F.isModObjAction.smul ≫ e.hom = ((GLC 2) ◁ e.hom) ≫ μ[GLC 2] ∧
         ∀ (S : CSch) (p₁ p₂ : S ⟶ D.P),
           ∃! g : S ⟶ GLC 2, F.act S g p₁ = p₂) ∧
    (let Y := (standardProjectiveO1 1).1
     let H := (standardProjectiveO1 1).2
     ∃ (hH : HAmple Y H)
       (pol : Stack.StableMapPolarizationData Y H hH 0 2 (by decide))
       (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH 0 2 (by decide) pol)
       (F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
         Y H hH 0 2 (by decide) pol D),
       (∀ (S : CSch) (g : S ⟶ GLC 5) (p : S ⟶ D.P),
         F.act S g p = lift g p ≫ F.isModObjAction.smul) ∧
       ∃ (p : (𝟙_ CSch) ⟶ D.P) (g : (𝟙_ CSch) ⟶ GLC 5),
         g ≠ 1 ∧ F.act (𝟙_ CSch) g p = p) := by
  exact ⟨frameAction_general, frameAction_p1_degree_one, frameAction_p1_degree_two⟩

end HodgeAtoms
