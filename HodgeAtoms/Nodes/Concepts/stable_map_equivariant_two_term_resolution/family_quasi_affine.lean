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
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.second_bundle
public import Mathlib.AlgebraicGeometry.QuasiAffine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.fine_quasi_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.torsor_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.HilbertGraph
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
/-- For an arbitrary universal stable map `U` over a rigidified cut of the marked graph locus, with
the property of the frame torsor and coordinates with that property, there are a fine moduli scheme
of framed stable maps and exponents `s` and `m` such that every scheme affine over it on which the
second bundle with these exponents becomes free of finite rank is quasi-affine. -/
theorem exists_fine_exponents_isQuasiAffine_of_family (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left] {n d : ℕ}
    (hd : 3 ≤ 3 * d + n) {H : InvertibleSheaf Y.over.left}
    (hHi : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
      IsVeryAmple K (pullback Y.over.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
    (pol : StableMapPolarizationData Y.over H hH n d hd)
    {W : Scheme.{0}}
    {q : W ⟶ (relativeProjectiveE Base (3 * d + n - 2)).left} {r : W ⟶ Y.over.left} {w : W ⟶ Base} {hq : q ≫ (relativeProjectiveE Base (3 * d + n - 2)).hom = w}
    (hWp : IsPullback q r (relativeProjectiveE Base (3 * d + n - 2)).hom Y.over.hom)
    {hwP : IsGrothendieckProjective w} {hwF : LocallyOfFinitePresentation w}
    {hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H))}
    {D : Loci w (bihomogeneousHilbertScheme W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).hom
      (universalIdeal W w ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2)))
        ((InvertibleSheaf.pullback r).obj H) hA
        (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val n (relativeProjectiveE Base (3 * d + n - 2)).hom (relativeProjectiveO1 Base (3 * d + n - 2)) q hq}
    {hlfp : LocallyOfFinitePresentation (pullback.snd ((universalIdeal W w
      ((InvertibleSheaf.pullback q).obj (relativeProjectiveO1 Base (3 * d + n - 2))) ((InvertibleSheaf.pullback r).obj H) hA
      (graphPolynomial (R := ℚ) (3 * d + n - 2) d)).val.subschemeι ≫ pullback.fst _ w)
        D.unmarked.inclusion)}
    {hr : r ≫ Y.over.hom = w} (cut : HilbertGraphRigidifiedCut D Y.over r hr H d)
    (U : FiberwiseStableTrivial D Y.over r hr H cut.toMarked)
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H)
    (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
      (Scheme.Modules.pushforward (relativeProjectiveE Base (3 * d + n - 2)).hom).obj (relativeProjectiveO1 Base (3 * d + n - 2)).obj)
    (hU :
      let Q := relativeProjectiveE Base (3 * d + n - 2)
      let O1 := relativeProjectiveO1 Base (3 * d + n - 2)
      let base := testBase D cut.toMarked
      let C := U.F.curve.total
      let π := U.F.curve.toBase
      let p := U.iso.hom ≫ pullback.fst (curveToMarked D) cut.toMarked ≫ projToP D
      let L := (InvertibleSheaf.pullback p).obj O1
      let A := stableMapPolarization U.F.curve (U.F.map ≫ pullback.fst Y.over.hom base) H
      let rep := relativeLineIsomorphismRepresentingData C cut.space π L A
      let F := relativeLineIsomorphismFunctor C cut.space π L A
      let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm cut.space)
      (∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ cut.space),
        Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual A)) ≅
          InvertibleSheaf.trivial (pullback π t))) ∧
      (∀ x : cut.space, ∃ V : cut.space.Opens, x ∈ V ∧ Nonempty (Over.mk V.ι ⟶ rep.1)) ∧
      (∃ (τ : Sheaf.Torsor G) (i : τ.sheaf.obj ≅ F),
        ∀ (T : Over cut.space) (g : G.obj.obj (op T)) (a : τ.sheaf.obj.obj (op T)),
          letI := τ.mulAction (op T)
          let u : Γ(T.left, ⊤)ˣ := (abelianSheafToGrpSheafObjEquiv (Scheme.Gm cut.space) (op T)).symm g
          let A_T := (Scheme.Modules.pullback (pullback.fst π T.hom)).obj A.obj
          (i.hom.app (op T) (g • a)).hom =
            (i.hom.app (op T) a).hom ≫ A_T.globalSectionsSmul ((pullback.snd π T.hom).appTop u)) ∧
      let E := relativeProjectiveCarrier Base (3 * d + n - 2)
      let J := ULift.{0} (Fin ((3 * d + n - 2) + 1))
      letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
      let chart := affineBundleBasisComparison Base E J
        (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
      let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
      ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅ Proj.twistingSheaf grading 1),
        (∀ j : Fin ((3 * d + n - 2) + 1), (twist.hom.app ⊤)
          (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp)
            ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin ((3 * d + n - 2) + 1)) (op ⊤) j))) =
          Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩) ∧
        ∀ (T : Over cut.space) (point : T ⟶ rep.1),
          let t := T.hom ≫ base
          let pr := pullback.fst π T.hom
          let πT := pullback.snd π T.hom
          let ψ := rep.2.homEquiv point
          ∃ sq : CommSq (pr ≫ p) πT Q.hom t,
            let evaluation := (Scheme.Modules.pushforwardBaseChange sq).app O1.obj
            IsIso evaluation ∧
            ∃ frame : SheafOfModules.free (R := T.left.ringCatSheaf) (Fin ((3 * d + n - 2) + 1)) ≅
                (Scheme.Modules.pushforward πT).obj ((Scheme.Modules.pullback pr).obj A.obj),
              frame.hom =
                (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin ((3 * d + n - 2) + 1))).inv ≫
                (Scheme.Modules.pullback t).map coordinates.hom ≫ evaluation ≫
                (Scheme.Modules.pushforward πT).map
                  (((Scheme.Modules.pullbackComp pr p).inv.app O1.obj) ≫ ψ.hom)) :
    ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol) (s m : ℕ),
      ∀ ⦃V : Over Base⦄ (e : V ⟶ fine.P) (_ : IsAffineHom e.left) (R : ℕ)
        (_ : Nonempty (SheafOfModules.free (R := V.left.ringCatSheaf) (ULift.{0} (Fin R)) ≅
          (Scheme.Modules.pullback e.left).obj ((secondBundle pol s m).obj fine.P fine.u_univ))),
        V.left.IsQuasiAffine := by
  obtain ⟨fine, b, a, c, hc, hσ, hf, line, -⟩ := exists_fineModuliData_of_frame_parts
    (hlfp := hlfp) Y N i hd hHi hH pol hWp cut U hsheaf coordinates hU _ rfl _ rfl _ rfl _ rfl
  obtain ⟨s, m, main⟩ := exists_exponents_isQuasiAffine_of_lineIsomorphisms hq r hr pol hA _
    D cut U fine.u_univ fine.u_univ_stable
    (fun K _ _ s => by rw [fiberEulerDegree_def]; exact fine.u_univ_degree K s)
    b (relativeLineIsomorphismRepresentingData U.F.curve.total cut.space U.F.curve.toBase _ _).2
    a c hc hσ hf line
  exact ⟨fine, s, m, main⟩

end HodgeAtoms.Stack
