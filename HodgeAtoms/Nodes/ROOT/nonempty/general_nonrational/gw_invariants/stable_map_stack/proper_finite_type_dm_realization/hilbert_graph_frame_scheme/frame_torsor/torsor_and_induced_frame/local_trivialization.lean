module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.fibre_trivial_pushforward

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a genus-zero prestable family `f` and an invertible sheaf `W` that is trivial on every
geometric fibre, `W` is trivial over a neighbourhood of every point of the base. -/
@[blueprint "genus_zero_fibre_trivial_line_locally_trivial"]
theorem genusZero_exists_pullback_iso_unit_of_fiber_trivial
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) [PrestableFamily f] (hgenus : Stack.GenusZero f)
    (W : InvertibleSheaf Y)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z),
      Nonempty ((Scheme.Modules.pullback (pullback.fst f s)).obj W.obj ≅
        (InvertibleSheaf.trivial (pullback f s)).obj)) (z : Z) :
    ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst f U.ι)).obj W.obj ≅
        (InvertibleSheaf.trivial (pullback f U.ι)).obj) := by
  obtain ⟨hinv, hiso⟩ := genusZero_pushforward_isInvertible_of_fiber_trivial f hgenus W hfib
  have := hinv
  have := hiso
  let c : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj W.obj) ≅ W.obj :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app W.obj)
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    ((Scheme.Modules.pushforward f).obj W.obj)
  have htop : ⨆ i, t.X i = ⊤ := by
    simpa only [TopologicalSpace.IsOpenCover] using
      (_root_.Opens.coversTop_iff (T := (Z : Type u)) t.X).mp t.coversTop
  have hz : z ∈ ⨆ i, t.X i := by
    rw [htop]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  obtain ⟨U, hzU, ⟨eR⟩⟩ : ∃ U : Z.Opens, z ∈ U ∧
      Nonempty (SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf ≅
        ((Scheme.Modules.pushforward f).obj W.obj).restrict U.ι) :=
    ⟨t.X i, hi, ⟨TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict (t.iso i)⟩⟩
  refine ⟨U, hzU, ⟨?_⟩⟩
  let eU : (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward f).obj W.obj) ≅
      SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app _ ≪≫ eR.symm
  let eT : (Scheme.Modules.pullback U.ι).obj ((Scheme.Modules.pushforward f).obj W.obj) ≅
      (InvertibleSheaf.trivial (U : Scheme.{u})).obj :=
    eU ≪≫ (InvertibleSheaf.trivialObjIsoUnit (U : Scheme.{u})).symm
  exact (Scheme.Modules.pullback (pullback.fst f U.ι)).mapIso c.symm ≪≫
    (Scheme.Modules.pullbackComp (pullback.fst f U.ι) f).app _ ≪≫
    (Scheme.Modules.pullbackCongr (pullback.condition (f := f) (g := U.ι))).app _ ≪≫
    (Scheme.Modules.pullbackComp (pullback.snd f U.ι) U.ι).symm.app _ ≪≫
    (Scheme.Modules.pullback (pullback.snd f U.ι)).mapIso eT ≪≫
    InvertibleSheaf.pullbackTrivialObjIso _

end HodgeAtoms
