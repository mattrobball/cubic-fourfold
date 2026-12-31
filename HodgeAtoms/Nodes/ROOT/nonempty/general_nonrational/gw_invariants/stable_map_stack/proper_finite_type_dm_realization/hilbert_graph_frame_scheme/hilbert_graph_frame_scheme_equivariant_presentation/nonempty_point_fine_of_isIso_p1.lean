module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- A framed fine moduli scheme of degree-one unmarked stable maps to a projective line has a
complex point: the identity map of the line, with any frame. -/
@[blueprint "nonempty_point_fine_of_isIso_p1"]
theorem nonempty_point_fine_of_isIso_p1 (Y : CSch) (j : Y ⟶ (standardProjectiveO1 1).1)
    (hj : IsIso j.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2)))
    (hd : 3 ≤ 3 * 1 + 0)
    (pol : StableMapPolarizationData Y
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2) hH 0 1 hd)
    (fine : FineModuliSchemeOfFramedStableMapsData Y
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2) hH 0 1 hd pol) :
    Nonempty ((𝟙_ CSch) ⟶ fine.P) := by
  obtain ⟨hH0, pol0, D0, F0, -, p0, -⟩ := frameAction_exists.2.1
  have : IsIso ((Over.forget _).map j) := hj
  have : IsIso j := isIso_of_reflects_iso j (Over.forget _)
  let k : (standardProjectiveO1 1).1 ⟶ Y := inv j
  have hkj : k.left ≫ j.left = 𝟙 _ := by
    rw [← Over.comp_left]
    simp [k]
  let ξ := D0.pullbackObj (𝟙_ CSch) p0
  let h : pullback (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom ⟶
      pullback Y.hom (𝟙_ CSch).hom :=
    pullback.map _ _ _ _ k.left (𝟙 _) (𝟙 _) (by simp [Over.w k]) (by simp)
  have hh : h ≫ pullback.snd Y.hom (𝟙_ CSch).hom =
      pullback.snd (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom := by
    simp [h]
  have : IsIso k.left := inferInstanceAs (IsIso ((Over.forget _).map (inv j)))
  have : IsIso h := by
    dsimp only [h]
    infer_instance
  let ξ' := ξ.of.obj.postcomp h hh
  have hstab : PrestableMap.IsStableMap ξ' :=
    (PrestableMap.isStableMap_postcomp_iff ξ.of.obj h hh).mpr (D0.pullback_stable _ p0)
  let v : MarkedMapObject Y.hom (𝟙_ CSch).hom 0 := ⟨⟨ξ', ξ.of.property⟩⟩
  have hfst : h ≫ pullback.fst Y.hom (𝟙_ CSch).hom ≫ j.left =
      pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom := by
    dsimp only [h]
    rw [pullback.lift_fst_assoc, Category.assoc, hkj, Category.comp_id]
  have hdeg : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ (𝟙_ CSch).left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2)) = ((1 : ℕ) : ℤ) := by
    intro K _ _ s
    intro C_s p_C
    letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
    have hmor : (p_C ≫ (v.of.obj.map ≫ pullback.fst Y.hom (𝟙_ CSch).hom)) ≫ j.left =
        p_C ≫ (ξ.of.obj.map ≫ pullback.fst (standardProjectiveO1 1).1.hom (𝟙_ CSch).hom) := by
      exact (Category.assoc _ _ _).trans (congrArg (p_C ≫ ·) ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans (congrArg (ξ.of.obj.map ≫ ·) hfst))))
    refine (InvertibleSheaf.eulerDegree_congr K ((ObjectProperty.ι _).mapIso
      ((InvertibleSheaf.pullbackCompIsoOfEq hmor).app (standardProjectiveO1 1).2))).trans ?_
    exact D0.pullback_degree _ p0 K s
  obtain ⟨𝒰, h𝒰⟩ := pol.pushforward_locallyFree_rank (𝟙_ CSch) v hstab hdeg
  have : Subsingleton (𝟙_ CSch).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have : Nonempty (𝟙_ CSch).left := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  obtain ⟨x⟩ := this
  let i := 𝒰.idx x
  have : Surjective (𝒰.f i) := ⟨fun y => by
    obtain rfl := Subsingleton.elim x y
    exact 𝒰.covers x⟩
  have : IsIso (𝒰.f i) := by
    have : Epi (𝒰.f i).base := (TopCat.epi_iff_surjective _).mpr (𝒰.f i).surjective
    exact IsOpenImmersion.isIso (𝒰.f i)
  obtain ⟨φ⟩ := h𝒰 i
  have := Scheme.Modules.isEquivalence_pullback (𝒰.f i)
  let M := (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf (𝟙_ CSch) v).obj
  let J := ULift.{0} (Fin (3 * 1 + 0 - 1))
  let ψ : (Scheme.Modules.pullback (𝒰.f i)).obj
        (SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J) ≅
      (Scheme.Modules.pullback (𝒰.f i)).obj M :=
    SheafOfModules.pullbackObjFreeIso (𝒰.f i).toRingCatSheafHom J ≪≫ φ.symm
  let frame_v : SheafOfModules.free (R := (𝟙_ CSch).left.ringCatSheaf) J ≅ M :=
    (Scheme.Modules.pullback (𝒰.f i)).preimageIso ψ
  obtain ⟨⟨a, -, -⟩, -⟩ := fine.universal_bijection (𝟙_ CSch) v hstab hdeg frame_v
  exact ⟨a⟩

end HodgeAtoms
