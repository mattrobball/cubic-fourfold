module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stable_contracted_curve_three_markings

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Being constant on points is invariant under isomorphism of prestable maps. -/
theorem subsingleton_range_map_of_iso {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F G : PrestableMap q n} (e : F ≅ G) (h : (Set.range F.map).Subsingleton) :
    (Set.range G.map).Subsingleton := by
  refine h.anti ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨e.inv.curve.hom x,
    (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(e.inv.hom_comp_map) x)⟩

/-- Having genus zero is invariant under isomorphism of prestable maps. -/
theorem genusZero_of_iso {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ} {F G : PrestableMap q n}
    (e : F ≅ G) (h : GenusZero F.curve.toBase) : GenusZero G.curve.toBase := by
  have h1 : IsIso e.inv.curve.hom := (PrestableMap.isIso_iff_isIso_hom e.inv).1 inferInstance
  exact GenusZero.of_isPullback (g' := e.inv.curve.hom) (g := 𝟙 S)
    (IsPullback.of_horiz_isIso ⟨by
      rw [Category.comp_id]
      exact e.inv.curve.hom_comp_toBase⟩) h

/-- If the base change along a composite is constant on points, so is the iterated base change. -/
theorem subsingleton_range_map_pullback_pullback {V S T U : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (g : T ⟶ S) (h : U ⟶ T)
    (H : (Set.range (F.pullback (h ≫ g)).map).Subsingleton) :
    (Set.range ((F.pullback g).pullback h).map).Subsingleton := by
  have h1 := subsingleton_range_map_of_iso (F.pullbackCompIso g h).symm H
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine (pullbackLeftPullbackSndIso q g h).hom.homeomorph.injective ?_
  have h2 := h1 ⟨x, rfl⟩ ⟨y, rfl⟩
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h2.trans (Scheme.Hom.comp_apply _ _ _))

/-- If a base change is constant on points, so is the base change of the map followed by a
morphism of targets. -/
theorem subsingleton_range_map_pullback_postcomp {V V' S T : Scheme.{u}} {q : V ⟶ S}
    {q' : V' ⟶ S} {n : ℕ} (F : PrestableMap q n) (c : V ⟶ V') (hc : c ≫ q' = q) (g : T ⟶ S)
    (H : (Set.range (F.pullback g).map).Subsingleton) :
    (Set.range ((F.postcomp c hc).pullback g).map).Subsingleton := by
  rw [PrestableMap.pullback_postcomp]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans
    ((congrArg _ (H ⟨x, rfl⟩ ⟨y, rfl⟩)).trans (Scheme.Hom.comp_apply _ _ _).symm)

/-- A stable genus-zero map over an algebraically closed field that is constant on points has at
least three markings. -/
theorem three_le_of_subsingleton_range_map {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {V : Scheme.{u}}
    {q : V ⟶ Spec (.of Ω)} {n : ℕ} (F : PrestableMap q n) (hg : GenusZero F.curve.toBase)
    (hF : F.IsStableMap) (h : (Set.range F.map).Subsingleton) : 3 ≤ n := by
  refine stable_contracted_curve_three_markings_field F hg hF fun E hE => ?_
  refine (PrestableMap.isContractedComponent_iff _).2 ⟨hE, ?_⟩
  refine Set.Subsingleton.anti ?_ (Set.image_subset_range _ _)
  have hinj : Function.Injective (pullback.fst q (𝟙 (Spec (.of Ω)))) :=
    (pullback.fst q (𝟙 (Spec (.of Ω)))).homeomorph.injective
  have key : ∀ z, pullback.fst q (𝟙 (Spec (.of Ω))) ((F.pullback (𝟙 (Spec (.of Ω)))).map z) =
      F.map (pullback.fst F.curve.toBase (𝟙 (Spec (.of Ω))) z) := fun z =>
    (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congr($(F.pullback_map_fst (𝟙 (Spec (.of Ω)))) z).trans (Scheme.Hom.comp_apply _ _ _))
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact hinj ((key x).trans ((h ⟨_, rfl⟩ ⟨_, rfl⟩).trans (key y).symm))

end HodgeAtoms.Stack
