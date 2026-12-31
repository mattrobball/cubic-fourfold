module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.frame_change_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.frame_change_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.geometric_aut_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.scalar_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.scalar_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.scalar_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.scalar_transport

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators MonObj

namespace HodgeAtoms

local notation "CSch" => Over (Spec (CommRingCat.of ℂ))

/-- The general frame-change action: for arbitrary target, polarization and
representing data, the inverse-convention GL action exists with free central
scalar action, stabilizers identified with automorphisms of the underlying
stable map, and finite stabilizers at geometric points. -/
@[blueprint "frame_action_general"]
theorem frameAction_general :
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
              F.act S g p = p})) := by
  intro GLC HAmple Y H hH n d hd pol D transport
  have tr : ∀ (S : CSch) (u v : Stack.MarkedMapObject Y.hom S.hom n) (b : u ≅ v),
      transport S u v b = (Stack.markedTransport pol S u v b.hom).hom := fun S u v b =>
    Stack.frameComparison_eq_markedTransport (pol := pol) u v b _ rfl _ _ _ _
  obtain ⟨F⟩ := Stack.frameChangeTransformation_exists D
  refine ⟨F, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro S p s scalar hs
    obtain ⟨ρ, -, hρ, hst⟩ := Stack.frameChange_stabilizer F S p
    obtain ⟨a, ha⟩ := (hst _).1 hs
    obtain ⟨x, hx⟩ := Stack.diagonalGroupSchemeHom_scalar_matrix ℂ
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
      (ULift.up (Multiplicative.ofAdd 1)) (3 * d + n - 1) S s
    have hg : (F.glAut S (ρ a)).hom = Scheme.Modules.globalSectionsSmul _ (x : Γ(S.left, ⊤)) := by
      rw [ha]
      exact (F.glAut_matrix S _).trans (Stack.freeMatrixHom_scalar _ _
        (fun i => (hx i.down i.down).trans (ite_eq_left rfl))
        (fun i j hij => (hx i.down j.down).trans (ite_eq_right fun h => hij (ULift.ext h))))
    have h1 : a = 1 := Stack.markedMap_aut_eq_one_of_scalar pol S _ (D.pullback_stable S p)
      (fun K _ _ s => D.pullback_degree S p K s) a x
      (Stack.hom_eq_globalSectionsSmul_of_conj (D.pullbackFrame S p) _ _
        ((congrArg Iso.hom (hρ a)).symm.trans hg))
    have hs1 : s ≫ scalar = 1 := by rw [← ha, h1, map_one]
    refine Stack.diagonalGroupSchemeHom_scalar_eq_one ℂ
      TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup
      (ULift.up (Multiplicative.ofAdd 1)) ?_ (3 * d + n - 1) (by omega) S s hs1
    rw [← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
    rintro ⟨m⟩
    refine Subgroup.mem_zpowers_iff.2 ⟨Multiplicative.toAdd m, ULift.ext ?_⟩
    have h1m : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd m = m :=
      Multiplicative.toAdd.injective (by simp)
    exact (map_zpow (MulEquiv.ulift : ULift (Multiplicative ℤ) ≃* Multiplicative ℤ)
      (ULift.up (Multiplicative.ofAdd 1)) (Multiplicative.toAdd m)).trans h1m
  · intro S p
    obtain ⟨ρ, hinj, hρ, hst⟩ := Stack.frameChange_stabilizer F S p
    refine ⟨ρ, hinj, fun a => ?_, hst⟩
    exact (congrArg Iso.hom (hρ a)).trans
      (congrArg (fun k => (D.pullbackFrame S p).hom ≫ k ≫ (D.pullbackFrame S p).inv)
        (tr S _ _ a.asIso).symm)
  · intro K _ _ _ S p
    obtain ⟨ρ, -, -, hst⟩ := Stack.frameChange_stabilizer F S p
    have : Finite (Aut (D.pullbackObj S p)) :=
      Stack.markedMap_finite_aut Y.hom n K S.hom _ (D.pullback_stable S p)
    refine Finite.of_surjective
      (fun a : Aut (D.pullbackObj S p) => ⟨ρ a, (hst _).2 ⟨a, rfl⟩⟩) ?_
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := (hst g).1 hg
    exact ⟨a, Subtype.ext ha⟩

end HodgeAtoms
