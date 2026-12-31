module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_hilbert_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fibre_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.family_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_isomorphism_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_curve_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.cut_point_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.curve_projection_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Let `U` be the universal stable map over a rigidified cut of the marked Hilbert graph and let `rep`
represent the isomorphisms from the pull-back of the coordinate line bundle to the polarization of
`U`. If maps to the coordinate scheme are given by their coordinate sections and these sections give
a frame over `rep`, then the pull-back of `U` to `rep` with this frame is the universal pair of fine
moduli data for framed stable maps. -/
theorem exists_fineModuliData_of_cut (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hHi : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
    (pol : StableMapPolarizationData Y.over H hH n d hd)
    {W Q : Scheme.{0}} {qB : Q ⟶ Base} [IsSeparated qB] {O1 : InvertibleSheaf Q}
    {q : W ⟶ Q} {r : W ⟶ Y.over.left} {w : W ⟶ Base} {hq : q ≫ qB = w}
    (hWp : IsPullback q r qB Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    {hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H))}
    {D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj O1)
        ((InvertibleSheaf.pullback r).obj H) hA
        (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val n qB O1 q hq}
    {hlfp : LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj O1) ((InvertibleSheaf.pullback r).obj H) hA
      (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val.subschemeι ≫ pullback.fst _ w)
        D.unmarked.inclusion)}
    {hr : r ≫ Y.over.hom = w} (cut : HilbertGraphRigidifiedCut D Y.over r hr H d)
    (U : FiberwiseStableTrivial D Y.over r hr H cut.toMarked)
    {e : ℕ} (coords : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward qB).obj O1.obj)
    (hx : ⨆ k, O1.obj.nonvanishingLocus ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k)) = ⊤)
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H)
    (hmaps : ∀ {X : Scheme.{0}} (b : X ⟶ Base) (L : InvertibleSheaf X)
      (s : Fin (e + 1) → Γ(L.obj, ⊤)), ⨆ k, L.obj.nonvanishingLocus (s k) = ⊤ →
      ∃ (g : X ⟶ Q) (_ : g ≫ qB = b) (ψ : (Scheme.Modules.pullback g).obj O1.obj ≅ L.obj),
        ∀ k, ψ.hom.app ⊤ (g.pullbackSectionsLE O1.obj ⊤ ⊤ g.preimage_top.ge ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) = s k)
    (hcoord : ∀ {X : Scheme.{0}} (L : InvertibleSheaf X) (s : Fin (e + 1) → Γ(L.obj, ⊤))
      (g₁ g₂ : X ⟶ Q) (_ : g₁ ≫ qB = g₂ ≫ qB)
      (θ₁ : (Scheme.Modules.pullback g₁).obj O1.obj ≅ L.obj)
      (θ₂ : (Scheme.Modules.pullback g₂).obj O1.obj ≅ L.obj)
      (_ : ∀ k, θ₁.hom.app ⊤ (g₁.pullbackSectionsLE O1.obj ⊤ ⊤ g₁.preimage_top.ge ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) = s k)
      (_ : ∀ k, θ₂.hom.app ⊤ (g₂.pullbackSectionsLE O1.obj ⊤ ⊤ g₂.preimage_top.ge ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) = s k),
      g₁ = g₂)
    (e1 : ULift.{0} (Fin (3 * d + n - 1)) ≃ Fin (e + 1))
    {R : Over cut.space} (rep : (relativeLineIsomorphismFunctor U.F.curve.total cut.space U.F.curve.toBase
      ((InvertibleSheaf.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj O1) (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H)).RepresentableBy R)
    (hft : LocallyOfFiniteType R.hom)
    (hqc : QuasiCompact R.hom)
    (frame0 : SheafOfModules.free (R := R.left.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward (pullback.snd U.F.curve.toBase R.hom)).obj
        ((Scheme.Modules.pullback (pullback.fst U.F.curve.toBase R.hom)).obj
          (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H).obj))
    (hframe0 : ∀ k : Fin (e + 1),
      (Scheme.Modules.Hom.app (X := R.left) frame0.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := R.left.sheaf) (Fin (e + 1)) (op ⊤) k) =
      (Scheme.Modules.Hom.app (X := pullback U.F.curve.toBase R.hom)
        (rep.homEquiv (𝟙 R)).hom ⊤)
        ((pullback.fst U.F.curve.toBase R.hom).pullbackSectionsLE
          ((Scheme.Modules.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj O1.obj) ⊤ ⊤ le_rfl
          ((U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D).pullbackSectionsLE O1.obj ⊤ ⊤ le_rfl ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))))) :
    ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol)
      (b : fine.P ⟶ Over.mk (testBase D cut.toMarked)) (a : Over.mk b.left ≅ R),
      ∃ (c : fine.u_univ.of.obj.curve.total ≅ pullback U.F.curve.toBase (Over.mk b.left).hom)
        (_ : c.hom ≫ pullback.snd U.F.curve.toBase (Over.mk b.left).hom =
          fine.u_univ.of.obj.curve.toBase),
        (∀ i, fine.u_univ.of.obj.curve.marking i ≫ c.hom ≫
          pullback.fst U.F.curve.toBase (Over.mk b.left).hom = b.left ≫ U.F.curve.marking i) ∧
        c.hom ≫ pullback.fst U.F.curve.toBase (Over.mk b.left).hom ≫
            (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) =
          fine.u_univ.of.obj.map ≫ pullback.fst Y.over.hom fine.P.hom ∧
        ∃ line : (Scheme.Modules.pullback c.hom).obj
            ((Scheme.Modules.pullback (pullback.fst U.F.curve.toBase (Over.mk b.left).hom)).obj
              (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H).obj) ≅ (pol.sheaf fine.P fine.u_univ).obj,
          ∀ k : Fin (3 * d + n - 1),
            (line.hom.app ⊤) (c.hom.pullbackSectionsLE _ ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := pullback U.F.curve.toBase (Over.mk b.left).hom)
                  (rep.homEquiv a.hom).hom ⊤)
                ((pullback.fst U.F.curve.toBase (Over.mk b.left).hom).pullbackSectionsLE
                  ((Scheme.Modules.pullback (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D)).obj O1.obj) ⊤ ⊤ le_rfl
                  ((U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D).pullbackSectionsLE O1.obj ⊤ ⊤ le_rfl ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) (e1 (ULift.up k)))))))) =
              (Scheme.Modules.Hom.app (X := fine.P.left) fine.frame_univ.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := fine.P.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) (ULift.up k)) := by
  let x : MarkedMapObject Y.over.hom (Over.mk (testBase D cut.toMarked)).hom n :=
    ⟨⟨U.F, by
      have hg := U.stable_object.obj.of.property
      rw [U.stable_object_eq] at hg
      exact hg⟩⟩
  have hxst : PrestableMap.IsStableMap x.of.obj := by
    change PrestableMap.IsStableMap U.F
    rw [← U.stable_object_eq]
    exact U.stable_object.property
  exact exists_fineModuliData_of_line_isomorphisms pol hsheaf
    (B' := Over.mk (testBase D cut.toMarked)) x hxst
    (fun K _ _ s => fiberEulerDegree_F_of_cut_degree D Y.over _ _ H d cut U K s)
    O1 (U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D) (stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom (testBase D cut.toMarked)) H)
    (eqToIso (congrArg (fun M => M.obj) (hsheaf (Over.mk (testBase D cut.toMarked)) x).symm))
    rep
    (by
      change LocallyOfFiniteType (R.hom ≫ testBase D cut.toMarked)
      rw [testBase_def]
      have := cut.locallyOfFiniteType_over_base
      infer_instance)
    (by
      change QuasiCompact (R.hom ≫ testBase D cut.toMarked)
      rw [testBase_def]
      have := cut.quasiCompact_over_base
      infer_instance)
    (fun k => ((Scheme.Modules.Hom.app (X := Base) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) k))) hx e1 frame0 hframe0 U.toFrame_comp hcoord
    (fun T v a₁ a₂ hb t₁ t₂ k₁ k₂ l₁ l₂ hp hf => cut_point_unique cut U v.of.obj.curve.toBase
      v.of.obj.curve.marking (fun g g' h₁ h₂ => hWp.hom_ext h₁ h₂)
      (fun b b' γ γ' hb h₁ h₂ hγ =>
        hilbertGraph_point_unique _ _ _ _ _ _ v.of.obj.curve.toBase b b' γ γ' hb h₁ h₂ hγ)
      a₁ a₂ hb t₁ t₂ k₁ k₂ l₁ l₂ hp hf)
    (fun S v v_stable v_deg frame_v => exists_framed_curve_point (hlfp := hlfp) Y N i hd hHi hH pol hWp cut U coords hx S v
      (hsheaf S v) (fun s hs => hmaps _ (pol.sheaf S v) s hs) v_stable v_deg e1 frame_v)

end HodgeAtoms.HilbertGraph
