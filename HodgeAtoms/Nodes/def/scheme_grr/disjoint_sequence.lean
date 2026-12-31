module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Modules.DerivedIsoOpenImmersionCover
import StacksFrontier.AlgebraicGeometry.Picard.NormalizationComponents.PicardDisjointUnion
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductSheaf
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Stalk

/-! # Short exact sequences on a disjoint union of schemes -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)

universe u

namespace HodgeAtoms.SchemeGRR

variable {N : Scheme.{u}} {I : Type u} {Z : I → Scheme.{u}} (ι : ∀ x, Z x ⟶ N)

/-- A module on one piece is zero on the other pieces. -/
private theorem isZero_restrict_pushforward {A B : Scheme.{u}} (a : A ⟶ N) (b : B ⟶ N)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : Disjoint (Set.range a) (Set.range b))
    (M : B.Modules) :
    IsZero ((Scheme.Modules.restrictFunctor a).obj ((Scheme.Modules.pushforward b).obj M)) := by
  refine Stacks.SheafOfModules.isZero_of_forall_subsingleton_sections _ fun T => ?_
  refine Stacks.Picard.subsingleton_presheaf_obj_of_eq_bot M (W := b ⁻¹ᵁ (a ''ᵁ T.unop)) ?_
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨t, -, ht⟩ := hx
  exact Set.disjoint_left.mp h ⟨t, ht⟩ ⟨x, rfl⟩

variable [Finite I] [∀ x, IsOpenImmersion (ι x)]

/-- The sum of the direct images of modules on the pieces. -/
private noncomputable abbrev glue (M : ∀ x, (Z x).Modules) : N.Modules :=
  ⨁ fun x => (Scheme.Modules.pushforward (ι x)).obj (M x)

/-- The map from the restriction of the sum to one piece. -/
private noncomputable def glueHom (M : ∀ x, (Z x).Modules) (m : I) :
    (Scheme.Modules.restrictFunctor (ι m)).obj (glue ι M) ⟶ M m :=
  (Scheme.Modules.restrictFunctor (ι m)).map (biproduct.π _ m) ≫
    (Scheme.Modules.restrictAdjunction (ι m)).counit.app (M m)

private theorem isIso_glueHom (h : ∀ x y, x ≠ y → Disjoint (Set.range (ι x)) (Set.range (ι y)))
    (M : ∀ x, (Z x).Modules) (m : I) : IsIso (glueHom ι M m) := by
  classical
  have := Fintype.ofFinite I
  let R := Scheme.Modules.restrictFunctor (ι m)
  let F := fun x => (Scheme.Modules.pushforward (ι x)).obj (M x)
  have : IsIso (R.map (biproduct.π F m)) := by
    refine ⟨R.map (biproduct.ι F m), ?_, ?_⟩
    · have t : 𝟙 (R.obj (⨁ F)) = ∑ k : I, R.map (biproduct.π F k) ≫ R.map (biproduct.ι F k) := by
        rw [← R.map_id, ← biproduct.total, R.map_sum]
        exact Finset.sum_congr rfl fun k _ => R.map_comp _ _
      refine Eq.trans (Finset.sum_eq_single (M := R.obj (⨁ F) ⟶ R.obj (⨁ F)) (s := Finset.univ)
        (f := fun k : I => R.map (biproduct.π F k) ≫ R.map (biproduct.ι F k)) m
        (fun k _ hk => ?_) fun hm => absurd (Finset.mem_univ m) hm).symm t.symm
      rw [(isZero_restrict_pushforward (ι m) (ι k) (h m k (Ne.symm hk)) (M k)).eq_of_tgt
        (R.map (biproduct.π F k)) 0, zero_comp]
    · rw [← R.map_comp, biproduct.ι_π_self, R.map_id]
  exact IsIso.comp_isIso

private theorem glueHom_naturality {M M' : ∀ x, (Z x).Modules} (f : ∀ x, M x ⟶ M' x) (m : I) :
    (Scheme.Modules.restrictFunctor (ι m)).map
        (biproduct.map fun x => (Scheme.Modules.pushforward (ι x)).map (f x)) ≫ glueHom ι M' m =
      glueHom ι M m ≫ f m := by
  have e := (Scheme.Modules.restrictAdjunction (ι m)).counit.naturality (f m)
  rw [glueHom, glueHom, ← Category.assoc, ← Functor.map_comp, biproduct.map_π, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg _ e

private theorem isIso_glueUnit (h : ∀ x y, x ≠ y → Disjoint (Set.range (ι x)) (Set.range (ι y)))
    (hc : ∀ y : N, ∃ i, y ∈ Set.range (ι i)) (M : N.Modules) :
    IsIso (biproduct.lift fun x => (Scheme.Modules.restrictAdjunction (ι x)).unit.app M :
      M ⟶ glue ι fun x => (Scheme.Modules.restrictFunctor (ι x)).obj M) := by
  refine Stacks.AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict_openImmersion _ ι hc
    fun m => ?_
  have := isIso_glueHom ι h (fun x => (Scheme.Modules.restrictFunctor (ι x)).obj M) m
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (glueHom ι (fun x => (Scheme.Modules.restrictFunctor (ι x)).obj M) m) this ?_
  rw [glueHom, ← Category.assoc, ← Functor.map_comp, biproduct.lift_π]
  have e := (Scheme.Modules.restrictAdjunction (ι m)).left_triangle_components M
  exact e ▸ inferInstanceAs (IsIso (𝟙 ((Scheme.Modules.restrictFunctor (ι m)).obj M)))

omit [Finite I] in
private theorem disjoint_range (hι : IsColimit (Cofan.mk N ι)) (x y : I) (hxy : x ≠ y) :
    Disjoint (Set.range (ι x)) (Set.range (ι y)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback a b hb.symm
  exact (Stacks.AlgebraicGeometry.isEmpty_of_commSq_of_isColimit_cofanMk hι hxy
    (pullback.condition (f := ι x) (g := ι y))).false z

/-- Two modules on a disjoint union whose restrictions to the pieces are isomorphic are
isomorphic. -/
theorem nonempty_iso_of_disjoint (hι : IsColimit (Cofan.mk N ι)) (M M' : N.Modules)
    (e : ∀ x, Nonempty ((Scheme.Modules.pullback (ι x)).obj M ≅
      (Scheme.Modules.pullback (ι x)).obj M')) : Nonempty (M ≅ M') := by
  have hc := Stacks.AlgebraicGeometry.exists_mem_range_of_isColimit_cofanMk hι
  have h := isIso_glueUnit ι (disjoint_range ι hι) hc M
  have h' := isIso_glueUnit ι (disjoint_range ι hι) hc M'
  exact ⟨@asIso _ _ _ _ _ h ≪≫ biproduct.mapIso (fun x => (Scheme.Modules.pushforward (ι x)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback (ι x)).app M ≪≫ (e x).some ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (ι x)).app M').symm)) ≪≫
    (@asIso _ _ _ _ _ h').symm⟩

omit [Finite I] in
/-- A module on a disjoint union whose restrictions to the pieces are locally free of rank `r` is
locally free of rank `r`. -/
theorem isFiniteLocallyFreeOfRank_of_disjoint (hι : IsColimit (Cofan.mk N ι)) (M : N.Modules) (r : ℕ)
    (h : ∀ x, IsFiniteLocallyFreeOfRank.{u, u, u} ((Scheme.Modules.pullback (ι x)).obj M) r) :
    IsFiniteLocallyFreeOfRank.{u, u, u} M r := by
  have hc := Stacks.AlgebraicGeometry.exists_mem_range_of_isColimit_cofanMk hι
  refine (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff M r).mp ?_
  refine Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top
    (fun x => (ι x).opensRange) (eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr (hc y)) fun x => ?_
  let k := (IsOpenImmersion.isoOfRangeEq (ι x).opensRange.ι (ι x) (by simp))
  have hk : k.hom ≫ ι x = (ι x).opensRange.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine Stacks.AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFreeOfRank.of_iso ?_
    ((Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ r).mpr
      (@Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback _ _ k.hom _ r (h x)))
  exact (Scheme.Modules.pullbackComp k.hom (ι x)).app M ≪≫
    (Scheme.Modules.pullbackCongr hk).app M ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (ι x).opensRange.ι).symm.app M

/-- Short exact sequences on the pieces of a disjoint union, whose middle terms are the restrictions
of one module, come from a short exact sequence on the union. -/
theorem exists_shortExact_of_disjoint (hι : IsColimit (Cofan.mk N ι)) (M : N.Modules)
    (S : ∀ x, ShortComplex (Z x).Modules) (hS : ∀ x, (S x).ShortExact)
    (e : ∀ x, Nonempty ((S x).X₂ ≅ (Scheme.Modules.pullback (ι x)).obj M)) :
    ∃ T : ShortComplex N.Modules, T.ShortExact ∧ Nonempty (T.X₂ ≅ M) ∧
      ∀ x, Nonempty ((Scheme.Modules.pullback (ι x)).obj T.X₁ ≅ (S x).X₁) ∧
        Nonempty ((Scheme.Modules.pullback (ι x)).obj T.X₃ ≅ (S x).X₃) := by
  have hc := Stacks.AlgebraicGeometry.exists_mem_range_of_isColimit_cofanMk hι
  have hd := disjoint_range ι hι
  have q := isIso_glueHom ι hd
  let T : ShortComplex N.Modules := ShortComplex.mk
    (biproduct.map fun x => (Scheme.Modules.pushforward (ι x)).map (S x).f :
      glue ι (fun x => (S x).X₁) ⟶ glue ι fun x => (S x).X₂)
    (biproduct.map fun x => (Scheme.Modules.pushforward (ι x)).map (S x).g :
      glue ι (fun x => (S x).X₂) ⟶ glue ι fun x => (S x).X₃) (by
      ext x
      simp only [biproduct.map_π, biproduct.map_π_assoc, Category.assoc, zero_comp, comp_zero,
        ← Functor.map_comp, (S _).zero, Functor.map_zero])
  have r (F : ∀ x, (Z x).Modules) (x : I) :
      Nonempty ((Scheme.Modules.pullback (ι x)).obj (glue ι F) ≅ F x) :=
    ⟨(Scheme.Modules.restrictFunctorIsoPullback (ι x)).symm.app _ ≪≫ @asIso _ _ _ _ _ (q F x)⟩
  refine ⟨T, ?_, ?_, fun x => ⟨r _ x, r _ x⟩⟩
  · refine Stacks.SheafOfModules.shortExact_of_forall_restrict ι T hc fun x => ?_
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (@asIso _ _ _ _ _ (q (fun x => (S x).X₁) x))
      (@asIso _ _ _ _ _ (q (fun x => (S x).X₂) x)) (@asIso _ _ _ _ _ (q (fun x => (S x).X₃) x)) ?_ ?_).symm
      (hS x)
    · exact (glueHom_naturality ι (fun x => (S x).f) x).symm
    · exact (glueHom_naturality ι (fun x => (S x).g) x).symm
  · have := isIso_glueUnit ι hd hc M
    exact ⟨biproduct.mapIso (fun x => (Scheme.Modules.pushforward (ι x)).mapIso ((e x).some ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (ι x)).app M).symm)) ≪≫ (@asIso _ _ _ _ _ this).symm⟩

end HodgeAtoms.SchemeGRR
