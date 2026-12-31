module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.quotient_epi
public section
open CategoryTheory Pretriangulated DerivedCategory
namespace HodgeAtoms

@[blueprint "HodgeAtoms.coneSpecialization_descendSingle"]
theorem coneSpecialization_descendSingle {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y Z : DerivedCategory B} {C : B}
    {d : X ⟶ Y} {β : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk d β δ ∈ distTriang _)
    (b : Z ⟶ (singleFunctor B (-1)).obj C)
    (hb : IsIso ((homologyFunctor B (-1)).map b)) :
    let π := (TStructure.t.truncGEπ (-1)).app Y
    ∃ (T : DerivedCategory B) (y : (TStructure.t.truncGE (-1)).obj Y ⟶ T)
      (z : T ⟶ X⟦(1 : ℤ)⟧) (p : T ⟶ (singleFunctor B (-1)).obj C),
      Triangle.mk (d ≫ π) y z ∈ distTriang _ ∧
      π ≫ y ≫ p = β ≫ b ∧ Epi ((homologyFunctor B (-1)).map p) := by
  intro π
  let t := TStructure.t (C := B)
  obtain ⟨T,y,z,ht⟩ := distinguished_cocone_triangle (d ≫ π)
  have hr := rot_of_distTriang _ (t.triangleLTGE_distinguished (-1) Y)
  let o := Triangulated.someOctahedron (show d ≫ π = d ≫ π from rfl) hd hr ht
  have h0 : t.IsLE ((t.triangleLTGE (-1)).obj Y).obj₁ (-2) := by
    exact t.isLE_truncLT_obj Y (-1) (-2)
  have h1 := t.isLE_of_iso (shiftShiftNeg ((t.triangleLTGE (-1)).obj Y).obj₁ (1 : ℤ)).symm (-2)
  obtain ⟨p,hp⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ o.mem) b
    (t.zero_of_isLE_of_isGE _ (-2) (-1) (by decide) h1 (by infer_instance))
  change b = o.m₁ ≫ p at hp
  refine ⟨T,y,z,p,ht,?_,?_⟩
  · rw [hp, ← Category.assoc β, o.comm₁, Category.assoc]
  · rw [hp, Functor.map_comp] at hb
    exact epi_of_epi ((homologyFunctor B (-1)).map o.m₁) _

theorem coneSpecialization_matchSingle {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] {X Y Z K L U : DerivedCategory B} {C P : B}
    {d : X ⟶ Y} {β : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk d β δ ∈ distTriang _)
    (b : Z ⟶ (singleFunctor B (-1)).obj C)
    (hb : IsIso ((homologyFunctor B (-1)).map b))
    {f : K ⟶ L} {u : L ⟶ U} {v : U ⟶ K⟦(1 : ℤ)⟧}
    (hS : Triangle.mk f u v ∈ distTriang _) (e : (singleFunctor B (-1)).obj P ≅ U)
    (a : K ⟶ X) (m : L ⟶ Y) :
    let π := (TStructure.t.truncGEπ (-1)).app Y
    f ≫ m ≫ π = a ≫ d ≫ π →
    Epi ((homologyFunctor B (-1)).map (m ≫ π)) →
    Epi ((homologyFunctor B 0).map a) →
    Mono ((homologyFunctor B 0).map (m ≫ π)) →
    ∃ l : P ⟶ C, Epi l ∧ u ≫ e.inv ≫ (singleFunctor B (-1)).map l = m ≫ β ≫ b := by
  intro π comm hm ha hm0
  obtain ⟨T,y,z,p,ht,hy,hp⟩ := coneSpecialization_descendSingle hd b hb
  obtain ⟨φ,-,hφ,hφe⟩ := coneSpecialization_quotientEpi hS ht a (m ≫ π) comm (-1) 0 rfl hm ha hm0
  let S := singleFunctor B (-1)
  let H := homologyFunctor B (-1)
  let l := S.preimage (e.hom ≫ φ.hom₃ ≫ p)
  have hl : S.map l = e.hom ≫ φ.hom₃ ≫ p := S.map_preimage _
  refine ⟨l,?_,?_⟩
  · have he : Epi (H.map (S.map l)) := by
      rw [hl, Functor.map_comp, Functor.map_comp]
      infer_instance
    let i := singleFunctorCompHomologyFunctorIso B (-1)
    have he' : H.map (S.map l) ≫ (i.app C).hom = (i.app P).hom ≫ l := i.hom.naturality l
    have : Epi ((i.app P).hom ≫ l) := he' ▸ (inferInstance : Epi (H.map (S.map l) ≫ (i.app C).hom))
    exact epi_of_epi (i.app P).hom l
  · have h₂ : u ≫ φ.hom₃ = φ.hom₂ ≫ y := φ.comm₂
    change u ≫ e.inv ≫ S.map l = _
    rw [hl, Iso.inv_hom_id_assoc, ← Category.assoc, h₂, hφ, Category.assoc,
      Category.assoc, hy]

end HodgeAtoms
