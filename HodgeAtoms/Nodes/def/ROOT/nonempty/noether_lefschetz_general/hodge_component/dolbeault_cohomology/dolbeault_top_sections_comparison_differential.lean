module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

@[blueprint "dolbeault_top_sections_comparison_differential"]
theorem HodgeAtoms.dolbeaultTopSectionsComparisonDifferential
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p : ℕ) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let forgetScalars := forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u}
    let eval := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens Y))
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p)
    let G := (eval.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    let K := (forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.dolbeaultComplex E Y ℂ p)
    (e : ∀ r : ℕ, G.X r ≅ K.X r) →
    (hvalue : ∀ (r : ℕ) (s : G.X r) (x : Y) (v : Fin (p + r) → E),
      let t := (TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p r).hom
        ((e r).hom s)
      (show ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms
        (F := ℂ) p r) from t).val.val x v = s.val.val ⟨x, trivial⟩ v) →
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      (e i).hom ≫ K.d i j = G.d i j ≫ (e j).hom := by
  dsimp only
  intro e hvalue i j hij
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let forgetScalars := forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u}
  let eval := (sheafSections J AddCommGrpCat.{u}).obj (op (⊤ : Opens Y))
  let : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
  let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p)
  let G := (eval.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
  have hj : j = i + 1 := (show i + 1 = j from hij).symm
  subst j
  apply ConcreteCategory.hom_ext
  intro a
  apply (ConcreteCategory.bijective_of_isIso
    (TauCeti.dolbeaultComplexXIso (E := E) (M := Y) (F := ℂ) p (i + 1)).hom).injective
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change (show ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms
    (F := ℂ) p (i + 1)) from
      (TauCeti.dolbeaultComplexXIso p (i + 1)).hom
        ((TauCeti.dolbeaultComplex E Y ℂ p).d i (i + 1) ((e i).hom a))).val.val x v =
    ((TauCeti.dolbeaultComplexXIso p (i + 1)).hom
      ((e (i + 1)).hom (G.d i (i + 1) a))).val.val x v
  rw [TauCeti.dolbeaultComplex_d_apply]
  simp only [Iso.inv_hom_id_apply]
  let W : Opens Y := ⊤
  let s : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p i :=
    (TauCeti.dolbeaultComplexXIso p i).hom ((e i).hom a)
  let pull (q : ℕ) := TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := W))
    (TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val (E := E) W) p q
  have hpull_s : pull i s = a := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only [pull]
    rw [TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType,
      TauCeti.SmoothForm.coe_mpullback_subtype_val_apply]
    exact hvalue i a y.1 w
  have hnat := TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackType (F := ℂ) _
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := W))
    (TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val (E := E) W) p i s
  have hG : G.d i (i + 1) a =
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E W).delBarType (F := ℂ) p i a := by
    simp only [G, L, CategoryTheory.Functor.mapHomologicalComplex_obj_d,
      HodgeAtoms.dolbeaultSheafComplex, CochainComplex.of_d]
    rfl
  have hdiff : (pull (i + 1)
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).delBarType (F := ℂ) p i s)).val.val
        ⟨x, trivial⟩ v =
      (G.d i (i + 1) a).val.val ⟨x, trivial⟩ v := by
    rw [← hnat, hpull_s, ← hG]
  have hval : (pull (i + 1)
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).delBarType (F := ℂ) p i s)).val.val
        ⟨x, trivial⟩ v =
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).delBarType (F := ℂ) p i s).val.val x v := by
    dsimp only [pull]
    rw [TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType,
      TauCeti.SmoothForm.coe_mpullback_subtype_val_apply]
    rfl
  exact hval.symm.trans (hdiff.trans (hvalue (i + 1) (G.d i (i + 1) a) x v).symm)

end
