module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.fibre_trivial_pushforward
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Trace

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- For a genus-zero prestable family `f : Y ⟶ Z`, functions on an open of the base are the same
as functions on its preimage: `𝒪_Z ≅ f_* 𝒪_Y`. -/
@[blueprint "genus_zero_functions_from_base"]
theorem genusZero_app_bijective
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) [PrestableFamily f] (hgenus : Stack.GenusZero f)
    (W : Z.Opens) : Function.Bijective (f.app W) := by
  have hinv0 := (genusZero_pushforward_isInvertible_of_fiber_trivial f hgenus
    (InvertibleSheaf.trivial Y)
    (fun K _ _ s => ⟨InvertibleSheaf.pullbackTrivialObjIso _⟩)).1
  have iso0 : (InvertibleSheaf.trivial Y).obj ≅ SheafOfModules.unit Y.ringCatSheaf :=
    InvertibleSheaf.trivialObjIsoUnit Y
  have hinv : SheafOfModules.isInvertible Z
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) :=
    ObjectProperty.prop_of_iso _ ((Scheme.Modules.pushforward f).mapIso iso0) hinv0
  have := hinv
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf))
  have hloc : ∀ (i : t.I) (V : Z.Opens), V ≤ t.X i → Function.Bijective (f.app V) := by
    intro i V hV
    let e := Scheme.Modules.trivializationCoordinate
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) (t.iso i)
      (homOfLE hV)
    let := (f.app V).hom.toAlgebra
    let e' : Γ(Y, f ⁻¹ᵁ V) ≃ₗ[Γ(Z, V)] Γ(Z, V) :=
      { toFun := fun s => e s
        invFun := fun r => e.symm r
        map_add' := fun a b => e.map_add a b
        map_smul' := fun r a => e.map_smul r a
        left_inv := fun s => e.symm_apply_apply s
        right_inv := fun r => e.apply_symm_apply r }
    change Function.Bijective (algebraMap Γ(Z, V) Γ(Y, f ⁻¹ᵁ V))
    cases subsingleton_or_nontrivial Γ(Z, V)
    · have : Subsingleton Γ(Y, f ⁻¹ᵁ V) := e'.toEquiv.subsingleton
      exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
    · have : Module.Free Γ(Z, V) Γ(Y, f ⁻¹ᵁ V) := Module.Free.of_equiv e'.symm
      exact Module.Free.bijective_algebraMap_of_finrank_eq_one
        (by rw [e'.finrank_eq, Module.finrank_self])
  have htop : ⨆ i, t.X i = ⊤ := by
    simpa only [TopologicalSpace.IsOpenCover] using
      (_root_.Opens.coversTop_iff (T := (Z : Type u)) t.X).mp t.coversTop
  have hbasis : TopologicalSpace.Opens.IsBasis
      (Set.range (fun V : {V : Z.Opens // ∃ i, V ≤ t.X i} => V.1)) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hx
    have hx' : x ∈ ⨆ i, t.X i := by
      rw [htop]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    exact ⟨U ⊓ t.X i, ⟨⟨_, i, inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  have hiso : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
    refine AlgebraicGeometry.Scheme.Modules.Hom.isIso_of_isBasis
      (M := SheafOfModules.unit Z.ringCatSheaf)
      (N := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf))
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) hbasis (fun V => ?_)
    obtain ⟨i, hi⟩ := V.2
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hloc i V.1 hi)
  have happ := (AlgebraicGeometry.Scheme.Modules.Hom.isIso_iff_isIso_app
    (M := SheafOfModules.unit Z.ringCatSheaf)
    (N := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf))
    (φ := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).mp hiso W
  exact (ConcreteCategory.isIso_iff_bijective (Scheme.Modules.Hom.app
    (M := SheafOfModules.unit Z.ringCatSheaf)
    (N := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf))
    (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) W)).mp happ

end HodgeAtoms
