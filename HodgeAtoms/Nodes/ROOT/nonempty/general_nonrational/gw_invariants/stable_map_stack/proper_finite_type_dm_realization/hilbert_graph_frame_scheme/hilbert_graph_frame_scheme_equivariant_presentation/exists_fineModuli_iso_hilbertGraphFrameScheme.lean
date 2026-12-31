module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The literal Hilbert graph frame scheme carries fine moduli data for the stable-map
polarization: transport the framed-moduli theorem along the definition of the scheme. -/
@[blueprint "exists_fineModuli_iso_hilbertGraphFrameScheme"]
theorem exists_fineModuli_iso_hilbertGraphFrameScheme (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    ∃ (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
        letI : (pullback Y.over.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.over.hom s⟩
        IsVeryAmple K (pullback Y.over.hom s)
          ((InvertibleSheaf.pullback (pullback.fst Y.over.hom s)).obj H))
      (pol : StableMapPolarizationData Y.over H hH n d hd)
      (fine : FineModuliSchemeOfFramedStableMapsData Y.over H hH n d hd pol),
      (∀ (T : Over Base) (v : MarkedMapObject Y.over.hom T.hom n), pol.sheaf T v =
        stableMapPolarization v.of.obj.curve (v.of.obj.map ≫ pullback.fst Y.over.hom T.hom) H) ∧
      Nonempty (fine.P ≅ hilbertGraphFrameScheme Y N j n d hd) := by
  obtain ⟨hY, hA, hH, pol, hpol, fine, b, a, -⟩ := framedModuli Y N j n d hd
  have hPeq := hilbertGraphFrameScheme_eq Y N j n d hd hY hA
  refine ⟨hH, pol, fine, hpol, ⟨?_ ≪≫ eqToIso hPeq.symm⟩⟩
  refine Over.isoMk ((Over.forget _).mapIso a) ?_
  have h1 := Over.w a.hom
  have h2 := Over.w b
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans h2)

end HodgeAtoms.HilbertGraph
