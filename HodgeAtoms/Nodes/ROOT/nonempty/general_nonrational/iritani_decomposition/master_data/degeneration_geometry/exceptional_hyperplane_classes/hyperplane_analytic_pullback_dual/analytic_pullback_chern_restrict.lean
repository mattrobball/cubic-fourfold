module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».analytic_line_linearization

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.dual_bundle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.isomorphic_lines_first_chern_eq
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine

import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

open Scheme.Modules TopologicalSpace.Opens

/-- Read the coefficient of a section at a point in a specified frame. -/
private theorem frameAtPoint {Y : Over S} (y : ComplexPoint Y) (N : Y.left.Modules)
    {V D : Y.left.Opens} (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over V)
      PUnit ≅ N.over V) (i : D ⟶ V) (s : Γ(N, D))
    (h : (⊤ : (S).Opens) ≤ y.left ⁻¹ᵁ D) (hv : (⊤ : (S).Opens) ≤ y.left ⁻¹ᵁ V) :
    y.left.pullbackSectionsLE N D ⊤ h s =
      (Scheme.ΓSpecIso ↧ℂ).inv.hom (Point.evaluate D (trivializationCoordinate N e i s) y) •
        y.left.pullbackSectionsLE N V ⊤ hv (trivializationGenerator N e) := by
  let c := trivializationCoordinate N e i s
  have hy : y.left (IsLocalRing.closedPoint ℂ) ∈ D :=
    h (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (S).Opens) from trivial)
  have heval : Point.evaluate D c y =
      (Scheme.ΓSpecIso ↧ℂ).hom ((y.left.appLE D ⊤ h).hom c) := by
    rw [Point.evaluate, dite_eq_left (show y.underlying ∈ D from hy)]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.germ_stalkClosedPointTo (R := ↧ℂ) y.left D hy)) c
  have hc : (Scheme.ΓSpecIso ↧ℂ).inv.hom (Point.evaluate D c y) =
      (y.left.appLE D ⊤ h).hom c := by
    rw [heval]
    exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso ↧ℂ) _
  have hs := congrArg (y.left.pullbackSectionsLE N D ⊤ h)
    (eq_trivializationCoordinate_smul_map_trivializationGenerator N e i s)
  rw [LinearMap.map_smulₛₗ, y.left.pullbackSectionsLE_map N V ⊤ hv i h] at hs
  exact hs.trans (congrArg (fun r : Γ(S, ⊤) =>
    r • y.left.pullbackSectionsLE N V ⊤ hv (trivializationGenerator N e)) hc.symm)

/-- Compare the two frame vectors in the commuting square after evaluation at z. -/
private theorem frameSquareAtPoint {Y : Over S} {X W P : Scheme}
    {j : Y.left ⟶ X} {s : W ⟶ Y.left} {G : W ⟶ P} {a : P ⟶ X}
    (sq : CommSq s G j a) (M : X.Modules)
    (z : S ⟶ W) (z' : S ⟶ P) (hz : z' = z ≫ G)
    (y : ComplexPoint Y) (hy : z ≫ s = y.left)
    (U : X.Opens) (V : Y.left.Opens)
    (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over V)
      PUnit ≅ ((pullback j).obj M).over V) (u : Γ(M, U))
    (B : W.Opens) (hB : B ≤ s ⁻¹ᵁ V) (hb : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ B)
    (A : P.Opens) (hA : A ≤ a ⁻¹ᵁ U) (ha : (⊤ : (S).Opens) ≤ z' ⁻¹ᵁ A)
    (v w : ℂ)
    (hw : w = Point.evaluate (j ⁻¹ᵁ U ⊓ V)
      (trivializationCoordinate ((pullback j).obj M) e (infLERight (j ⁻¹ᵁ U) V)
        (j.pullbackSectionsLE M U _ inf_le_left u)) y * v) :
    let N := (pullback j).obj M
    let C := pullbackCongr hz ≪≫ (pullbackComp z G).symm
    ((pullback z).map ((pullbackCompIsoOfCommSq sq).hom.app M)).app ⊤
      ((Scheme.ΓSpecIso ↧ℂ).inv.hom w • z.pullbackSectionsLE _ B ⊤ hb
        (s.pullbackSectionsLE N V B hB (trivializationGenerator N e))) =
    (C.hom.app ((pullback a).obj M)).app ⊤
      ((Scheme.ΓSpecIso ↧ℂ).inv.hom v • z'.pullbackSectionsLE _ A ⊤ ha
        (a.pullbackSectionsLE M U A hA u)) := by
  let N := (pullback j).obj M
  let D := j ⁻¹ᵁ U ⊓ V
  let d := j.pullbackSectionsLE M U D inf_le_left u
  let b := trivializationGenerator N e
  let c := Point.evaluate D (trivializationCoordinate N e (infLERight (j ⁻¹ᵁ U) V) d) y
  let R := (Scheme.ΓSpecIso ↧ℂ).inv.hom
  have hzA : (⊤ : (S).Opens) ≤ (z ≫ G) ⁻¹ᵁ A := hz ▸ ha
  have hzV : (⊤ : (S).Opens) ≤ (z ≫ s) ⁻¹ᵁ V := hb.trans (Set.preimage_mono hB)
  have hzU : (⊤ : (S).Opens) ≤ ((z ≫ s) ≫ j) ⁻¹ᵁ U := by
    rw [Category.assoc, sq.w, ← Category.assoc]
    exact hzA.trans (Set.preimage_mono hA)
  have hzD : (⊤ : (S).Opens) ≤ (z ≫ s) ⁻¹ᵁ D := fun _ h => ⟨hzU h, hzV h⟩
  let O := s ⁻¹ᵁ D ⊓ G ⁻¹ᵁ A
  have ho : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ O := fun _ h => ⟨hzD h, hzA h⟩
  have hcoord : (z ≫ s).pullbackSectionsLE N D ⊤ hzD d =
      R c • (z ≫ s).pullbackSectionsLE N V ⊤ hzV b := by
    have h (p : S ⟶ Y.left) (he : p = y.left) (hd : ⊤ ≤ p ⁻¹ᵁ D) (hv : ⊤ ≤ p ⁻¹ᵁ V) :
        p.pullbackSectionsLE N D ⊤ hd d = R c • p.pullbackSectionsLE N V ⊤ hv b := by
      subst p
      exact frameAtPoint y N e (infLERight (j ⁻¹ᵁ U) V) d hd hv
    exact h _ hy hzD hzV
  have hsec : R c • z.pullbackSectionsLE _ B ⊤ hb (s.pullbackSectionsLE N V B hB b) =
      z.pullbackSectionsLE _ O ⊤ ho (s.pullbackSectionsLE N D O inf_le_left d) := by
    rw [← s.pullbackSectionsLE_comp N V z B hB hb,
      ← s.pullbackSectionsLE_comp N D z O inf_le_left ho, hcoord, Hom.app_smul]
  have hscaled : R w • z.pullbackSectionsLE _ B ⊤ hb (s.pullbackSectionsLE N V B hB b) =
      R v • z.pullbackSectionsLE _ O ⊤ ho (s.pullbackSectionsLE N D O inf_le_left d) := by
    rw [← hsec, smul_smul, show w = c * v from hw, mul_comm c v, map_mul]
  let F : (pullback s).obj N ⟶ (pullback G).obj ((pullback a).obj M) :=
    (pullbackCompIsoOfCommSq sq).hom.app M
  have hF : F.app O (s.pullbackSectionsLE N D O inf_le_left d) =
      G.pullbackSectionsLE _ A O inf_le_right (a.pullbackSectionsLE M U A hA u) :=
    pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq M U D inf_le_left A hA O
      inf_le_left inf_le_right u
  let C := pullbackCongr hz ≪≫ (pullbackComp z G).symm
  have hC (r : Γ((pullback a).obj M, A)) :
      (C.hom.app ((pullback a).obj M)).app ⊤ (z'.pullbackSectionsLE _ A ⊤ ha r) =
      z.pullbackSectionsLE _ O ⊤ ho (G.pullbackSectionsLE _ A O inf_le_right r) := by
    simp only [C, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Hom.comp_app,
      ConcreteCategory.comp_apply]
    rw [z'.pullbackSectionsLE_congr _ A ⊤ ha hz, G.pullbackSectionsLE_comp _ A z O inf_le_right ho]
  change ((pullback z).map F).app ⊤ (R w • z.pullbackSectionsLE _ B ⊤ hb
    (s.pullbackSectionsLE N V B hB b)) = (C.hom.app ((pullback a).obj M)).app ⊤
      (R v • z'.pullbackSectionsLE _ A ⊤ ha (a.pullbackSectionsLE M U A hA u))
  rw [hscaled, Hom.app_smul, Hom.app_smul, z.pullbackSectionsLE_naturality _ O ⊤ ho F,
    hF, hC]

/-- Cancel the comparison isomorphisms in the square of the two lifted actions. -/
private theorem compareLiftScalars {A Q A' Q' : (S).Modules}
    (F : A ≅ Q) (G : A' ⟶ Q') (u : A ≅ A') (w : Q ≅ Q')
    (comm : F.hom ≫ w.hom = u.hom ≫ G)
    (b : Γ(A, ⊤)) (hb : Function.Injective (fun r : Γ(S, ⊤) => r • b))
    (r s : ℂ) (k : Γ(Q, ⊤)) (k' : Γ(Q', ⊤)) (b' : Γ(A', ⊤))
    (hF : F.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv.hom r • b) = k)
    (hG : G.app ⊤ b' = k')
    (hu : u.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv.hom s • b) = b')
    (hw : w.hom.app ⊤ k = k') : s = r := by
  have hi (e : A ≅ Q') : Function.Injective (e.hom.app ⊤) := by
    intro x y h
    have he (v : Γ(A, ⊤)) : e.inv.app ⊤ (e.hom.app ⊤ v) = v := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e.hom_inv_id,
        Hom.id_app, ConcreteCategory.id_apply]
    exact (he x).symm.trans ((congrArg (e.inv.app ⊤) h).trans (he y))
  have hs : (Scheme.ΓSpecIso ↧ℂ).inv.hom s = (Scheme.ΓSpecIso ↧ℂ).inv.hom r := by
    apply hb
    apply hi (F ≪≫ w)
    refine Eq.trans (b := k') ?_ (Eq.symm ?_)
    · rw [Iso.trans_hom, comm, Hom.comp_app, ConcreteCategory.comp_apply, hu, hG]
    · rw [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, hF, hw]
  have h := congrArg (fun x : Γ(S, ⊤) => (Scheme.ΓSpecIso ↧ℂ).hom.hom x) hs
  simpa using h

/-- The point of the product is functorial under a morphism preserving both projections. -/
private theorem mapTorusPair {Y X : Over S} (j : Y ⟶ X)
    (g : (T ⊗ Y).left ⟶ (T ⊗ X).left)
    (hf : g ≫ (fst T X).left = (fst T Y).left)
    (hq : g ≫ (snd T X).left = (snd T Y).left ≫ j.left)
    (t : ComplexPoint T) (y : ComplexPoint Y) :
    (CartesianMonoidalCategory.lift t (Point.map j y)).left =
      (CartesianMonoidalCategory.lift t y).left ≫ g := by
  have hg : g ≫ (T ⊗ X).hom = (T ⊗ Y).hom := by
    rw [← Over.w (fst T X), ← Category.assoc, hf, Over.w]
  let G : T ⊗ Y ⟶ T ⊗ X := Over.homMk g hg
  have h₁ : G ≫ fst T X = fst T Y := Over.OverMorphism.ext hf
  have h₂ : G ≫ snd T X = snd T Y ≫ j := Over.OverMorphism.ext hq
  have he : CartesianMonoidalCategory.lift t (Point.map j y) =
      CartesianMonoidalCategory.lift t y ≫ G := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, h₁, lift_fst, lift_fst]
    · rw [Category.assoc, h₂, ← Category.assoc, lift_snd, lift_snd]
      rfl
  exact congrArg Over.Hom.left he

/-- The evaluated section equation survives transport through a natural comparison
between pullback functors. -/
private theorem transportLiftEquation {X : Scheme} (z : S ⟶ X)
    {A B : X.Modules} (φ : A ⟶ B) (U : X.Opens) (h : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ U)
    (b : Γ(A, U)) (d : Γ(B, U)) (r s : Γ(S, ⊤))
    (eqn : r • z.pullbackSectionsLE B U ⊤ h (φ.app U b) =
      s • z.pullbackSectionsLE B U ⊤ h d)
    {F : X.Modules ⥤ (S).Modules} (C : pullback z ⟶ F) :
    (F.map φ).app ⊤ ((C.app A).app ⊤ (r • z.pullbackSectionsLE A U ⊤ h b)) =
      (C.app B).app ⊤ (s • z.pullbackSectionsLE B U ⊤ h d) := by
  have hn := C.naturality φ
  have hsec := congrArg (fun f : (pullback z).obj A ⟶ F.obj B =>
    f.app ⊤ (r • z.pullbackSectionsLE A U ⊤ h b)) hn
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at hsec
  refine hsec.symm.trans (congrArg ((C.app B).app ⊤) ?_)
  rw [Hom.app_smul, z.pullbackSectionsLE_naturality A U ⊤ h φ, eqn]

open Bundle in
/-- Apply the equivariant isomorphism criterion using evaluation against the Hom dual. -/
private theorem chernOfLineEquiv
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L L' : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [∀ y, AddCommGroup (L' y)] [∀ y, Module ℂ (L' y)]
    [∀ y, TopologicalSpace (L' y)] [TopologicalSpace (TotalSpace ℂ L')]
    [FiberBundle ℂ L'] [VectorBundle ℂ ℂ L']
    (ρL : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hL₁ : ∀ (y : Y) (v : L y),
      (⟨(1 : ℂˣ) • y, ρL 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hLₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρL (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρL s (t • y) (ρL t y v)⟩)
    (hLcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρL p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (ρLp : ∀ (t : ℂˣ) (y : Y), L' y →L[ℂ] L' (t • y))
    (hLp₁ : ∀ (y : Y) (v : L' y),
      (⟨(1 : ℂˣ) • y, ρLp 1 y v⟩ : TotalSpace ℂ L') = ⟨y, v⟩)
    (hLpₘ : ∀ (s t : ℂˣ) (y : Y) (v : L' y),
      (⟨(s * t) • y, ρLp (s * t) y v⟩ : TotalSpace ℂ L') =
        ⟨s • t • y, ρLp s (t • y) (ρLp t y v)⟩)
    (hLpcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L' =>
      (⟨p.1 • p.2.1, ρLp p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L')))
    (e : ∀ (y : Y), L' y ≃L[ℂ] L y)
    (he_cont : Continuous (fun p : TotalSpace ℂ L' =>
      (⟨p.1, e p.1 p.2⟩ : TotalSpace ℂ L)))
    (he_equiv : ∀ (t : ℂˣ) (y : Y) (v : L' y),
      e (t • y) (ρLp t y v) = ρL t y (e y v)) :
    equivariantFirstChernClass Y L' ρLp hLp₁ hLpₘ hLpcont =
      equivariantFirstChernClass Y L ρL hL₁ hLₘ hLcont := by
  let D := fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y
  letI : TopologicalSpace (Bundle.TotalSpace ℂ D) :=
    TopologicalSpace.induced (fun p : Bundle.TotalSpace ℂ D =>
      (⟨p.1, p.2⟩ : Bundle.TotalSpace (ℂ →L[ℂ] ℂ) D)) inferInstance
  obtain ⟨fb, vb, hd₁, hdₘ, hdcont, heval⟩ := equivariantDualBundleAction L ρL
    hL₁ hLₘ hLcont
  obtain ⟨pair, hp, hc, hperf⟩ := lineDualEvaluationPairing L
  let ρD (t : ℂˣ) (y : Y) : D y →L[ℂ] D (t • y) :=
    let invF : L (t • y) →L[ℂ] L y :=
      congrArg (fun z => L (t • y) →L[ℂ] L z) (inv_smul_smul t y) ▸
        ρL t⁻¹ (t • y)
    invF.precomp (G := ℂ)
  refine @equivariantFirstChernClass_eq_of_equivariantIso Y _ _ _ L L' D
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fb vb
    ρL hL₁ hLₘ hLcont ρLp hLp₁ hLpₘ hLpcont
    ρD hd₁ hdₘ hdcont pair hc ?_ hperf e he_cont he_equiv
  intro t y v φ
  rw [hp, hp]
  exact heval t y φ v

/-- A square over the product schemes compares the two scalar equations on
sections after pulling back to the given complex point. -/
private theorem comparePullbackSections {W X : Scheme} (G : W ⟶ X)
    (z : S ⟶ W) (z' : S ⟶ X) (hz : z' = z ≫ G)
    {A Q : W.Modules} {A' Q' : X.Modules}
    (ψ : A ≅ Q) (φ : A' ⟶ Q') (ua : A ≅ (pullback G).obj A')
    (uq : Q ≅ (pullback G).obj Q') (hcomm : ψ.hom ≫ uq.hom = ua.hom ≫ (pullback G).map φ)
    (U : W.Opens) (hU : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ U)
    (V : X.Opens) (hV : (⊤ : (S).Opens) ≤ z' ⁻¹ᵁ V)
    (b : Γ(A, U)) (d : Γ(Q, U)) (b' : Γ(A', V)) (d' : Γ(Q', V))
    (hinj : Function.Injective (fun r : Γ(S, ⊤) => r • z.pullbackSectionsLE A U ⊤ hU b))
    (v w v' w' r : ℂ) :
    let R := (Scheme.ΓSpecIso ↧ℂ).inv.hom
    let C := pullbackCongr hz ≪≫ (pullbackComp z G).symm
    R r • z.pullbackSectionsLE Q U ⊤ hU (ψ.hom.app U b) =
      R w • z.pullbackSectionsLE Q U ⊤ hU d →
    R v' • z'.pullbackSectionsLE Q' V ⊤ hV (φ.app V b') =
      R v • z'.pullbackSectionsLE Q' V ⊤ hV d' →
    ((pullback z).map ua.hom).app ⊤ (R w' • z.pullbackSectionsLE A U ⊤ hU b) =
      (C.hom.app A').app ⊤ (R v' • z'.pullbackSectionsLE A' V ⊤ hV b') →
    ((pullback z).map uq.hom).app ⊤ (R w • z.pullbackSectionsLE Q U ⊤ hU d) =
      (C.hom.app Q').app ⊤ (R v • z'.pullbackSectionsLE Q' V ⊤ hV d') →
    w' = r := by
  intro R C hH hL ha hq
  let P := pullback z
  have hp : (P.mapIso ψ).hom ≫ (P.mapIso uq).hom =
      (P.mapIso ua).hom ≫ P.map ((pullback G).map φ) :=
    (P.map_comp _ _).symm.trans ((congrArg P.map hcomm).trans (P.map_comp _ _))
  refine compareLiftScalars (P.mapIso ψ) (P.map ((pullback G).map φ)) (P.mapIso ua)
    (P.mapIso uq) hp (z.pullbackSectionsLE A U ⊤ hU b) hinj r w'
    (R w • z.pullbackSectionsLE Q U ⊤ hU d)
    ((C.hom.app Q').app ⊤ (R v • z'.pullbackSectionsLE Q' V ⊤ hV d'))
    ((C.hom.app A').app ⊤ (R v' • z'.pullbackSectionsLE A' V ⊤ hV b')) ?_ ?_ ha hq
  · rw [Functor.mapIso_hom, Hom.app_smul, z.pullbackSectionsLE_naturality A U ⊤ hU ψ.hom]
    exact hH
  · exact transportLiftEquation z' φ V hV b' d' (R v') (R v) hL (F := pullback G ⋙ P) C.hom

/-- The seven-factor equation identifies the analytic lifts in the preferred
frames, after rescaling by the evaluated coordinates of the pulled-back frames. -/
private theorem liftInPullbackFrames
    {Y Y' : Scheme} (pY : Y ⟶ S) (pY' : Y' ⟶ S)
    [ModObj T (Over.mk pY)] [ModObj T (Over.mk pY')]
    (L : InvertibleSheaf Y')
    (lin : CoherentLinearizationGeneral pY' L.obj)
    (j : Y ⟶ Y') (hj : j ≫ pY' = pY)
    (Gj : (T ⊗ Over.mk pY).left ⟶ (T ⊗ Over.mk pY').left)
    (hjA : (ModObj.smul (M := T) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := T) (X := Over.mk pY')).left)
    (hjQ : Gj ≫ (snd T (Over.mk pY')).left =
      (snd T (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst T (Over.mk pY')).left =
      (fst T (Over.mk pY)).left)
    (jl : CoherentLinearizationGeneral pY ((InvertibleSheaf.pullback j).obj L).obj)
    (hjl :
      let aY := (ModObj.smul (M := T) (X := Over.mk pY)).left
      let qY := (snd T (Over.mk pY)).left
      let aX := (ModObj.smul (M := T) (X := Over.mk pY')).left
      let qX := (snd T (Over.mk pY')).left
      jl.pullbackIso.hom =
        (Scheme.Modules.pullbackComp aY j).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp Gj aX).inv.app L.obj ≫
          (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gj qX).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp qY j).inv.app L.obj)
    (aL : AnalyticLineLinearization pY' _ L lin)
    (aH : AnalyticLineLinearization pY _ ((InvertibleSheaf.pullback j).obj L) jl) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let g : Over.mk pY ⟶ Over.mk pY' := Over.homMk j hj
    let f := Point.continuousMap g
    let H := (InvertibleSheaf.pullback j).obj L
    let l := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let m := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible H.obj
    let B := topologicalLineBundleOnPoints (Over.mk pY') L.obj l
    let A := topologicalLineBundleOnPoints (Over.mk pY) H.obj m
    ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk pY)) (v w w' : ℂ),
      (let i := B.indexAt (f y)
       let k := A.indexAt y
       w = Point.evaluate (j ⁻¹ᵁ l.X i ⊓ m.X k)
         (trivializationCoordinate H.obj (m.iso k) (infLERight (j ⁻¹ᵁ l.X i) (m.X k))
           (j.pullbackSectionsLE L.obj (l.X i) _ inf_le_left
             (trivializationGenerator L.obj (l.iso i)))) y * v) →
      (let i := B.indexAt (t • f y)
       let k := A.indexAt (t • y)
       w' = Point.evaluate (j ⁻¹ᵁ l.X i ⊓ m.X k)
         (trivializationCoordinate H.obj (m.iso k) (infLERight (j ⁻¹ᵁ l.X i) (m.X k))
           (j.pullbackSectionsLE L.obj (l.X i) _ inf_le_left
             (trivializationGenerator L.obj (l.iso i)))) (t • y) * (show ℂ from aL.lift t (f y) v)) →
      w' = (show ℂ from aH.lift t y w) := by
  intro g f H l m B A t y v w w' hsource htarget
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let a := (ModObj.smul (M := T) (X := Over.mk pY)).left
  let q := (snd T (Over.mk pY)).left
  let a' := (ModObj.smul (M := T) (X := Over.mk pY')).left
  let q' := (snd T (Over.mk pY')).left
  let t₀ : ComplexPoint T := toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let z := (CartesianMonoidalCategory.lift t₀ y).left
  let z' := (CartesianMonoidalCategory.lift t₀ (f y)).left
  have hz : z' = z ≫ Gj := mapTorusPair g Gj hjF hjQ t₀ y
  have hzy : z ≫ q = y.left := congrArg Over.Hom.left (lift_snd t₀ y)
  have hzt : z ≫ a = (t • y).left := by
    have ht : t₀ = ClosedPointAction.pointsEquiv.symm t := by
      change (toUnit (𝟙_ (Over S))) ≫ _ = _
      rw [toUnit_unit, Category.id_comp]
    change (CartesianMonoidalCategory.lift t₀ y).left ≫ a = _
    rw [ht]
    rfl
  let i := B.indexAt (f y)
  let i' := B.indexAt (t • f y)
  let k := A.indexAt y
  let k' := A.indexAt (t • y)
  let U := q ⁻¹ᵁ m.X k ⊓ a ⁻¹ᵁ m.X k'
  let V := q' ⁻¹ᵁ l.X i ⊓ a' ⁻¹ᵁ l.X i'
  let b := a.pullbackSectionsLE H.obj (m.X k') U inf_le_right
    (trivializationGenerator H.obj (m.iso k'))
  let d := q.pullbackSectionsLE H.obj (m.X k) U inf_le_left
    (trivializationGenerator H.obj (m.iso k))
  let b' := a'.pullbackSectionsLE L.obj (l.X i') V inf_le_right
    (trivializationGenerator L.obj (l.iso i'))
  let d' := q'.pullbackSectionsLE L.obj (l.X i) V inf_le_left
    (trivializationGenerator L.obj (l.iso i))
  obtain ⟨hU, hH⟩ := aH.lift_eq t y w
  obtain ⟨hV, hL⟩ := aL.lift_eq t (f y) v
  let P := pullback z
  let sa : CommSq a Gj j a' := ⟨hjA⟩
  let sq : CommSq q Gj j q' := ⟨hjQ.symm⟩
  let ua := (pullbackCompIsoOfCommSq sa).app L.obj
  let uq := (pullbackCompIsoOfCommSq sq).app L.obj
  have hcomm : jl.pullbackIso.hom ≫ uq.hom =
      ua.hom ≫ (pullback Gj).map lin.pullbackIso.hom := by
    have hfac : jl.pullbackIso.hom =
        ua.hom ≫ (pullback Gj).map lin.pullbackIso.hom ≫ uq.inv := by
      refine hjl.trans ?_
      simp only [ua, uq, Iso.app_hom, Iso.app_inv, pullbackCompIsoOfCommSq_hom_app,
        pullbackCompIsoOfCommSq_inv_app, Category.assoc]
      rw [show (pullbackCongr sq.w).inv.app L.obj = (pullbackCongr hjQ).hom.app L.obj
        from Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_symm_inv_app hjQ L.obj]
    exact (Iso.eq_comp_inv uq).mp (hfac.trans
      (Category.assoc ua.hom ((pullback Gj).map lin.pullbackIso.hom) uq.inv).symm)
  have hb : ((pullback a).obj H.obj).nonvanishingLocus b = U := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      nonvanishingLocus_trivializationGenerator]
    exact inf_eq_left.mpr inf_le_right
  have hinj := injective_smul_of_le_nonvanishingLocus
    (M := P.obj ((pullback a).obj H.obj)) (U := (⊤ : (S).Opens))
    (s := z.pullbackSectionsLE _ U ⊤ hU b) (by
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hb]
      exact le_inf le_rfl hU)
  refine comparePullbackSections Gj z z' hz (A := (pullback a).obj H.obj)
    (Q := (pullback q).obj H.obj) (A' := (pullback a').obj L.obj)
    (Q' := (pullback q').obj L.obj) jl.pullbackIso lin.pullbackIso.hom ua uq hcomm
    U hU V hV b d b' d' hinj v w (aL.lift t (f y) v) w' (aH.lift t y w) hH hL ?_ ?_
  · exact frameSquareAtPoint (Y := Over.mk pY) sa L.obj z z' hz (t • y) hzt (l.X i') (m.X k')
      (m.iso k') (trivializationGenerator L.obj (l.iso i')) U inf_le_right hU
      V inf_le_right hV (aL.lift t (f y) v) w' htarget
  · exact frameSquareAtPoint (Y := Over.mk pY) sq L.obj z z' hz y hzy (l.X i) (m.X k)
      (m.iso k) (trivializationGenerator L.obj (l.iso i)) U inf_le_left hU
      V inf_le_left hV v w hsource

/-- For an equivariant morphism `j : Y → Y'`, an invertible sheaf `L` on `Y'` with
linearization `lin`, and the linearization `jl` of `j * L` given by the seven-factor pullback
formula, any analytic realizations of `lin` and `jl` satisfy `c₁ᵀ(j * L) = j * c₁ᵀ(L)`, with
`j *` the Borel restriction along the induced map on complex points. -/
@[blueprint "analytic_pullback_chern_restrict"]
theorem analyticPullbackChern_restrict
    {Y Y' : Scheme} (pY : Y ⟶ S) (pY' : Y' ⟶ S)
    [ModObj T (Over.mk pY)] [ModObj T (Over.mk pY')]
    (L : InvertibleSheaf Y')
    (lin : CoherentLinearizationGeneral pY' L.obj)
    (j : Y ⟶ Y') (hj : j ≫ pY' = pY)
    (Gj : (T ⊗ Over.mk pY).left ⟶ (T ⊗ Over.mk pY').left)
    (hjA : (ModObj.smul (M := T) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := T) (X := Over.mk pY')).left)
    (hjQ : Gj ≫ (snd T (Over.mk pY')).left =
      (snd T (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst T (Over.mk pY')).left =
      (fst T (Over.mk pY)).left)
    (jl : CoherentLinearizationGeneral pY ((InvertibleSheaf.pullback j).obj L).obj)
    (hjl :
      let aY := (ModObj.smul (M := T) (X := Over.mk pY)).left
      let qY := (snd T (Over.mk pY)).left
      let aX := (ModObj.smul (M := T) (X := Over.mk pY')).left
      let qX := (snd T (Over.mk pY')).left
      jl.pullbackIso.hom =
        (Scheme.Modules.pullbackComp aY j).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp Gj aX).inv.app L.obj ≫
          (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gj qX).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp qY j).inv.app L.obj)
    (heq :
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk pY)),
        Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY') (t • y) =
          t • Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY') y)
    (aL : AnalyticLineLinearization pY' _ L lin)
    (aH : AnalyticLineLinearization pY _ ((InvertibleSheaf.pullback j).obj L) jl) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (Over.mk pY')
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (Over.mk pY)
    equivariantFirstChernClass (ComplexPoint (Over.mk pY))
        (topologicalLineBundleOnPoints (Over.mk pY)
          ((InvertibleSheaf.pullback j).obj L).obj
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
        aH.lift aH.lift_one aH.lift_mul aH.lift_continuous =
      ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY')) heq 2)
        (equivariantFirstChernClass (ComplexPoint (Over.mk pY'))
          (topologicalLineBundleOnPoints (Over.mk pY') L.obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
          aL.lift aL.lift_one aL.lift_mul aL.lift_continuous) := by
  classical
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Over.mk pY')
  letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (Over.mk pY)
  let f := Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY')
  let E := (topologicalLineBundleOnPoints (Over.mk pY') L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
  let addE : ∀ y, AddCommGroup (E y) := inferInstance
  let modE : ∀ y, Module ℂ (E y) := inferInstance
  letI : ∀ y, AddCommGroup (((⇑f) *ᵖ E) y) := fun y => addE (f y)
  letI : ∀ y, Module ℂ (((⇑f) *ᵖ E) y) := fun y => modE (f y)
  obtain ⟨ρP, hρP, hP₁, hPₘ, hPcont⟩ :=
    equivariantPullbackAction f heq E aL.lift aL.lift_one aL.lift_mul aL.lift_continuous
  have hpull := borelAssociatedPullbackEuler f heq E aL.lift aL.lift_one aL.lift_mul
    aL.lift_continuous ρP hρP hP₁ hPₘ hPcont
  have hcompare : equivariantFirstChernClass (ComplexPoint (Over.mk pY))
      (topologicalLineBundleOnPoints (Over.mk pY)
        ((InvertibleSheaf.pullback j).obj L).obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
      aH.lift aH.lift_one aH.lift_mul aH.lift_continuous =
      @equivariantFirstChernClass (ComplexPoint (Over.mk pY)) _ _ _ ((⇑f) *ᵖ E)
        (fun y => addE (f y)) (fun y => modE (f y)) _ _ _
        (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := E) f) ρP hP₁ hPₘ hPcont := by
    let g : Over.mk pY ⟶ Over.mk pY' := Over.homMk j hj
    let H := (InvertibleSheaf.pullback j).obj L
    let l := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
    let m := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible H.obj
    let B := topologicalLineBundleOnPoints (Over.mk pY') L.obj l
    let A := topologicalLineBundleOnPoints (Over.mk pY) H.obj m
    have hframes := analyticPullbackBundleFrames (Over.mk pY) (Over.mk pY') g L
    dsimp only at hframes
    rw [generalAnalyticLineBundle_eq (Over.mk pY') L,
      generalAnalyticLineBundle_eq (Over.mk pY) ((InvertibleSheaf.pullback g.left).obj L)] at hframes
    obtain ⟨e, Φ, _, hΦ, _, hframe⟩ := hframes
    have hcoeff (y : ComplexPoint (Over.mk pY)) (v : ℂ) (x : ComplexPoint (Over.mk pY'))
        (u : ℂ) (hx : f y = x) (hu : v = u) :
        let i := B.indexAt x
        let k := A.indexAt y
        (show ℂ from (e y).symm v) = Point.evaluate (j ⁻¹ᵁ l.X i ⊓ m.X k)
          (trivializationCoordinate H.obj (m.iso k) (infLERight (j ⁻¹ᵁ l.X i) (m.X k))
            (j.pullbackSectionsLE L.obj (l.X i) _ inf_le_left
              (trivializationGenerator L.obj (l.iso i)))) y * u := by
      subst x u
      dsimp only
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
      have h := hframe (B.indexAt (f y)) (A.indexAt y) y
        (B.mem_baseSet_at (f y)) (A.mem_baseSet_at y) v
      exact (A.coordChange_self _ y (A.mem_baseSet_at y) ((e y).symm v)).symm.trans
        (h.trans (congrArg₂ (fun a b : ℂ => a * b) rfl
          (B.coordChange_self _ (f y) (B.mem_baseSet_at (f y)) v)))
    have hcont : Continuous (fun p : Bundle.TotalSpace ℂ ((⇑f) *ᵖ E) =>
        (⟨p.1, (e p.1).symm p.2⟩ : Bundle.TotalSpace ℂ A.Fiber)) :=
      Φ.symm.continuous.congr hΦ
    have hequiv (t : ℂˣ) (y : ComplexPoint (Over.mk pY)) (v : ((⇑f) *ᵖ E) y) :
        (e (t • y)).symm (ρP t y v) = aH.lift t y ((e y).symm v) := by
      have hv : (show ℂ from ρP t y v) = (show ℂ from aL.lift t (f y) v) :=
        eq_of_heq (hρP t y v)
      have htarget := hcoeff (t • y) (ρP t y v) (t • f y) (aL.lift t (f y) v) (heq t y) hv
      exact liftInPullbackFrames pY pY' L lin j hj Gj hjA hjQ hjF jl hjl aL aH
        t y v ((e y).symm v) ((e (t • y)).symm (ρP t y v))
        (hcoeff y v (f y) v rfl rfl) htarget
    symm
    exact @chernOfLineEquiv (ComplexPoint (Over.mk pY)) _ _ _ A.Fiber ((⇑f) *ᵖ E)
      _ _ _ _ _ _ (fun y => addE (f y)) (fun y => modE (f y)) _ _ _
      (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := E) f)
      aH.lift aH.lift_one aH.lift_mul aH.lift_continuous ρP hP₁ hPₘ hPcont
      (fun y => (e y).symm) hcont hequiv
  exact hcompare.trans hpull.symm

/-- In any two local frames, evaluation after pulling the sheaf isomorphism back
to a point multiplies by its frame coefficient. -/
private theorem isoFrameAtProductPoint {Y : Over S} {X : Scheme}
    (f : X ⟶ Y.left) (z : S ⟶ X) (y : ComplexPoint Y) (hy : z ≫ f = y.left)
    {L M : Y.left.Modules} (e : L ⟶ M)
    (U V : Y.left.Opens)
    (u : Γ(L, U)) (m : SheafOfModules.free (R := Y.left.ringCatSheaf.over V)
      PUnit ≅ M.over V)
    (A B : X.Opens) (hA : A ≤ f ⁻¹ᵁ U) (hB : B ≤ f ⁻¹ᵁ V)
    (ha : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ A) (hb : (⊤ : (S).Opens) ≤ z ⁻¹ᵁ B)
    (v w : ℂ)
    (hw : w = Point.evaluate (U ⊓ V) (trivializationCoordinate M m (infLERight U V)
      (e.app _ (L.presheaf.map (infLELeft U V).op u))) y * v) :
    let R := (Scheme.ΓSpecIso ↧ℂ).inv.hom
    ((pullback z).map ((pullback f).map e)).app ⊤
      (R v • z.pullbackSectionsLE _ A ⊤ ha (f.pullbackSectionsLE L U A hA u)) =
      R w • z.pullbackSectionsLE _ B ⊤ hb
        (f.pullbackSectionsLE M V B hB (trivializationGenerator M m)) := by
  intro R
  let d := e.app _ (L.presheaf.map (infLELeft U V).op u)
  let c := Point.evaluate (U ⊓ V) (trivializationCoordinate M m (infLERight U V) d) y
  have hU : ⊤ ≤ (z ≫ f) ⁻¹ᵁ U := ha.trans (Set.preimage_mono hA)
  have hV : ⊤ ≤ (z ≫ f) ⁻¹ᵁ V := hb.trans (Set.preimage_mono hB)
  have hD : ⊤ ≤ (z ≫ f) ⁻¹ᵁ (U ⊓ V) := le_inf hU hV
  have key : (z ≫ f).pullbackSectionsLE M (U ⊓ V) ⊤ hD d =
      R c • (z ≫ f).pullbackSectionsLE M V ⊤ hV (trivializationGenerator M m) := by
    have h (p : S ⟶ Y.left) (hp : p = y.left) (hd : ⊤ ≤ p ⁻¹ᵁ (U ⊓ V))
        (hv : ⊤ ≤ p ⁻¹ᵁ V) :
        p.pullbackSectionsLE M (U ⊓ V) ⊤ hd d =
          R c • p.pullbackSectionsLE M V ⊤ hv (trivializationGenerator M m) := by
      subst p
      exact frameAtPoint y M m (infLERight U V) d hd hv
    exact h _ hy hD hV
  have hv : ((pullback (z ≫ f)).map e).app ⊤ ((z ≫ f).pullbackSectionsLE L U ⊤ hU u) =
      R c • (z ≫ f).pullbackSectionsLE M V ⊤ hV (trivializationGenerator M m) := by
    rw [← (z ≫ f).pullbackSectionsLE_map L U ⊤ hU (infLELeft U V) hD,
      (z ≫ f).pullbackSectionsLE_naturality L (U ⊓ V) ⊤ hD e]
    exact key
  have hnat := (pullbackComp z f).inv.naturality e
  rw [Functor.comp_map] at hnat
  rw [Hom.app_smul, ← f.pullbackSectionsLE_comp L U z A hA ha,
    ← f.pullbackSectionsLE_comp M V z B hB hb,
    ← ConcreteCategory.comp_apply, ← Hom.comp_app, ← hnat, Hom.comp_app,
    ConcreteCategory.comp_apply, hv, Hom.app_smul, smul_smul, show w = c * v from hw,
    mul_comm c v, map_mul]

/-- A coherent equivariant isomorphism induces a continuous equivariant
isomorphism on the analytified line bundles. -/
@[blueprint "analytic_linearization_equivariant_iso"]
theorem analyticLinearization_equivariantIso
    {Y : Scheme} (p : Y ⟶ S) [a : ModObj T (Over.mk p)]
    (L M : InvertibleSheaf Y)
    (l : CoherentLinearizationGeneral p L.obj)
    (m : CoherentLinearizationGeneral p M.obj)
    (e : L.obj ≅ M.obj)
    (he : (Scheme.Modules.pullback a.smul.left).map e.hom ≫ m.pullbackIso.hom =
      l.pullbackIso.hom ≫ (Scheme.Modules.pullback (snd T (Over.mk p)).left).map e.hom)
    (b : AnalyticLineLinearization p a L l)
    (c : AnalyticLineLinearization p a M m) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk p)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk p)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let B := topologicalLineBundleOnPoints (Over.mk p) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)
    let C := topologicalLineBundleOnPoints (Over.mk p) M.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)
    ∃ φ : ∀ y, B.Fiber y ≃L[ℂ] C.Fiber y,
      Continuous (fun v : Bundle.TotalSpace ℂ B.Fiber =>
        (⟨v.1, φ v.1 v.2⟩ : Bundle.TotalSpace ℂ C.Fiber)) ∧
      ∀ (t : ℂˣ) y (v : B.Fiber y), φ (t • y) (b.lift t y v) = c.lift t y (φ y v) := by
  intro B C
  classical
  let _ : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk p)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk p)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let r := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let s := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
  have h := generalAnalyticLineBundle_iso_frames (Over.mk p) L M e
  dsimp only at h
  rw [generalAnalyticLineBundle_eq (Over.mk p) L, generalAnalyticLineBundle_eq (Over.mk p) M] at h
  obtain ⟨φ, hφ, coeff⟩ := h
  refine ⟨φ, hφ, ?_⟩
  intro t y v
  let g := a.smul.left
  let q := (snd T (Over.mk p)).left
  let t₀ : ComplexPoint T := toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
  let z := (CartesianMonoidalCategory.lift t₀ y).left
  have hzq : z ≫ q = y.left := congrArg Over.Hom.left (lift_snd t₀ y)
  have hzg : z ≫ g = (t • y).left := by
    have ht : t₀ = ClosedPointAction.pointsEquiv.symm t := by
      change (toUnit (𝟙_ (Over S))) ≫ _ = _
      rw [toUnit_unit, Category.id_comp]
    change (CartesianMonoidalCategory.lift t₀ y).left ≫ g = _
    rw [ht]
    rfl
  let i := B.indexAt y
  let i' := B.indexAt (t • y)
  let k := C.indexAt y
  let k' := C.indexAt (t • y)
  let U := q ⁻¹ᵁ r.X i ⊓ g ⁻¹ᵁ r.X i'
  let V := q ⁻¹ᵁ s.X k ⊓ g ⁻¹ᵁ s.X k'
  let u := g.pullbackSectionsLE L.obj (r.X i') U inf_le_right
    (trivializationGenerator L.obj (r.iso i'))
  let d := q.pullbackSectionsLE L.obj (r.X i) U inf_le_left
    (trivializationGenerator L.obj (r.iso i))
  let u' := g.pullbackSectionsLE M.obj (s.X k') V inf_le_right
    (trivializationGenerator M.obj (s.iso k'))
  let d' := q.pullbackSectionsLE M.obj (s.X k) V inf_le_left
    (trivializationGenerator M.obj (s.iso k))
  obtain ⟨hU, hl⟩ := b.lift_eq t y v
  obtain ⟨hV, hm⟩ := c.lift_eq t y (φ y v)
  let P := pullback z
  let R := (Scheme.ΓSpecIso ↧ℂ).inv.hom
  let A := (pullback g).mapIso e
  let Q := (pullback q).mapIso e
  have comm : (P.mapIso m.pullbackIso).hom ≫ (P.mapIso Q.symm).hom =
      (P.mapIso A.symm).hom ≫ P.map l.pullbackIso.hom := by
    have h : m.pullbackIso.hom ≫ Q.inv = A.inv ≫ l.pullbackIso.hom := by
      apply (cancel_epi A.hom).mp
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, show A.hom ≫ m.pullbackIso.hom =
        l.pullbackIso.hom ≫ Q.hom from he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (P.map_comp _ _))
  have hb : ((pullback g).obj M.obj).nonvanishingLocus u' = V := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      nonvanishingLocus_trivializationGenerator]
    exact inf_eq_left.mpr inf_le_right
  have hinj := injective_smul_of_le_nonvanishingLocus
    (M := P.obj ((pullback g).obj M.obj)) (U := (⊤ : (S).Opens))
    (s := z.pullbackSectionsLE _ V ⊤ hV u') (by
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hb]
      exact le_inf le_rfl hV)
  have cancel {D E : (S).Modules} (f : D ≅ E) (x : Γ(D, ⊤)) (y : Γ(E, ⊤))
      (hx : f.hom.app ⊤ x = y) : f.inv.app ⊤ y = x := by
    subst y
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, f.hom_inv_id, Hom.id_app,
      ConcreteCategory.id_apply]
  refine compareLiftScalars (P.mapIso m.pullbackIso) (P.map l.pullbackIso.hom)
    (P.mapIso A.symm) (P.mapIso Q.symm) comm
    (z.pullbackSectionsLE _ V ⊤ hV u') hinj (c.lift t y (φ y v)) (φ (t • y) (b.lift t y v))
    (R (φ y v) • z.pullbackSectionsLE _ V ⊤ hV d')
    (R v • z.pullbackSectionsLE _ U ⊤ hU d)
    (R (b.lift t y v) • z.pullbackSectionsLE _ U ⊤ hU u) ?_ ?_ ?_ ?_
  · rw [Functor.mapIso_hom, Hom.app_smul, z.pullbackSectionsLE_naturality _ V ⊤ hV m.pullbackIso.hom]
    exact hm
  · dsimp only [P]
    rw [Hom.app_smul, z.pullbackSectionsLE_naturality ((pullback g).obj L.obj) U ⊤ hU l.pullbackIso.hom]
    exact hl
  · have hx := isoFrameAtProductPoint g z (t • y) hzg e.hom (r.X i') (s.X k')
      (trivializationGenerator L.obj (r.iso i')) (s.iso k') U V inf_le_right inf_le_right
      hU hV (b.lift t y v) (φ (t • y) (b.lift t y v)) (coeff _ _)
    exact cancel (P.mapIso A) _ _ hx
  · have hx := isoFrameAtProductPoint q z y hzq e.hom (r.X i) (s.X k)
      (trivializationGenerator L.obj (r.iso i)) (s.iso k) U V inf_le_left inf_le_left
      hU hV v (φ y v) (coeff y v)
    exact cancel (P.mapIso Q) _ _ hx

/-- An equivariant isomorphism of coherently linearized invertible sheaves
preserves the Borel Chern classes of their analytic realizations. -/
theorem analyticLinearization_iso_chern
    {Y : Scheme} (p : Y ⟶ S) [a : ModObj T (Over.mk p)]
    (L M : InvertibleSheaf Y)
    (l : CoherentLinearizationGeneral p L.obj)
    (m : CoherentLinearizationGeneral p M.obj)
    (e : L.obj ≅ M.obj)
    (he : (Scheme.Modules.pullback a.smul.left).map e.hom ≫ m.pullbackIso.hom =
      l.pullbackIso.hom ≫ (Scheme.Modules.pullback (snd T (Over.mk p)).left).map e.hom)
    (b : AnalyticLineLinearization p a L l)
    (c : AnalyticLineLinearization p a M m) :
    letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk p)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk p)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (Over.mk p)
    let B := topologicalLineBundleOnPoints (Over.mk p) L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)
    let C := topologicalLineBundleOnPoints (Over.mk p) M.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)
    equivariantFirstChernClass (ComplexPoint (Over.mk p)) B.Fiber
      b.lift b.lift_one b.lift_mul b.lift_continuous =
    equivariantFirstChernClass (ComplexPoint (Over.mk p)) C.Fiber
      c.lift c.lift_one c.lift_mul c.lift_continuous := by
  intro B C
  let _ : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk p)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk p)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ := complexPoint_continuousSMul (Over.mk p)
  obtain ⟨φ, hφ, hcomm⟩ := analyticLinearization_equivariantIso p L M l m e he b c
  exact chernOfLineEquiv C.Fiber B.Fiber c.lift c.lift_one c.lift_mul c.lift_continuous
    b.lift b.lift_one b.lift_mul b.lift_continuous φ hφ hcomm

end HodgeAtoms
