module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_pullback_delta_hom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Composition coherence for the pullback-tensor comparison of finite locally free sheaves. -/
@[blueprint "finite_locally_free_pullback_tensor_composition"]
theorem finiteLocallyFree_pullback_tensor_composition :
    let pb : ∀ {T' T : Scheme.{u}} (f : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
        (FiniteLocallyFreeSheaf.pullback f).obj (A ⊗ B) ≅
          (FiniteLocallyFreeSheaf.pullback f).obj A ⊗ (FiniteLocallyFreeSheaf.pullback f).obj B :=
      fun {_T' _T} f A B =>
        (Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback f) A B).symm
    ∀ {T'' T' T : Scheme.{u}} (a : T'' ⟶ T') (b : T' ⟶ T) (A B : FiniteLocallyFreeSheaf T),
      pb (a ≫ b) A B =
        ((FiniteLocallyFreeSheaf.pullbackComp a b).symm.app (A ⊗ B) ≪≫
          (FiniteLocallyFreeSheaf.pullback a).mapIso (pb b A B) ≪≫
          pb a ((FiniteLocallyFreeSheaf.pullback b).obj A) ((FiniteLocallyFreeSheaf.pullback b).obj B) ≪≫
          MonoidalCategory.tensorIso
            ((FiniteLocallyFreeSheaf.pullbackComp a b).app A)
            ((FiniteLocallyFreeSheaf.pullbackComp a b).app B)) := by
  intro pb T'' T' T a b A B
  let H : Scheme.Modules T' ⥤ Scheme.Modules T'' := Scheme.Modules.pullback a
  let K : Scheme.Modules T ⥤ Scheme.Modules T' := Scheme.Modules.pullback b
  let M (E : FiniteLocallyFreeSheaf T) : Scheme.Modules T := E.obj
  let G (E : FiniteLocallyFreeSheaf T) : Scheme.Modules T' :=
    ((FiniteLocallyFreeSheaf.pullback b).obj E).obj
  let S (E : FiniteLocallyFreeSheaf T) : Scheme.Modules T'' :=
    ((FiniteLocallyFreeSheaf.pullback a).obj ((FiniteLocallyFreeSheaf.pullback b).obj E)).obj
  let C (E : FiniteLocallyFreeSheaf T) : Scheme.Modules T'' :=
    ((FiniteLocallyFreeSheaf.pullback (a ≫ b)).obj E).obj
  let eS (E : FiniteLocallyFreeSheaf T) : S E ≅ H.obj (G E) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a ((FiniteLocallyFreeSheaf.pullback b).obj E))
  let eG (E : FiniteLocallyFreeSheaf T) : G E ≅ K.obj (M E) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b E)
  let eD (E : FiniteLocallyFreeSheaf T) : S E ≅ H.obj (K.obj (M E)) :=
    eqToIso (by simp only [S, H, K, M, FiniteLocallyFreeSheaf.pullback_obj_obj])
  let eC (E : FiniteLocallyFreeSheaf T) : C E ≅
      (Scheme.Modules.pullback (a ≫ b)).obj (M E) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (a ≫ b) E)
  let eT : ((FiniteLocallyFreeSheaf.pullback a).obj
      ((FiniteLocallyFreeSheaf.pullback b).obj A ⊗ (FiniteLocallyFreeSheaf.pullback b).obj B)).obj ≅
      H.obj (G A ⊗ G B) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a
      ((FiniteLocallyFreeSheaf.pullback b).obj A ⊗ (FiniteLocallyFreeSheaf.pullback b).obj B))
  let c := Scheme.Modules.pullbackComp a b
  have he (E : FiniteLocallyFreeSheaf T) : (eS E).hom ≫ H.map (eG E).hom = (eD E).hom := by
    simp [eS, eG, eD, H, K, M, G, S, eqToHom_map]
  have htransport :
      (eS (A ⊗ B)).hom ≫
          H.map ((eG (A ⊗ B)).hom ≫ Functor.OplaxMonoidal.δ K (M A) (M B) ≫
            ((eG A).inv ⊗ₘ (eG B).inv)) ≫ eT.inv ≫
        (eT.hom ≫ Functor.OplaxMonoidal.δ H (G A) (G B) ≫
          ((eS A).inv ⊗ₘ (eS B).inv)) ≫
        (((eD A).hom ≫ c.hom.app (M A) ≫ (eC A).inv) ⊗ₘ
          ((eD B).hom ≫ c.hom.app (M B) ≫ (eC B).inv)) =
      ((eD (A ⊗ B)).hom ≫ c.hom.app (M A ⊗ M B) ≫ (eC (A ⊗ B)).inv) ≫
        (eC (A ⊗ B)).hom ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (a ≫ b)) (M A) (M B) ≫
          ((eC A).inv ⊗ₘ (eC B).inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    rw [← Category.assoc, he,
      ← Functor.OplaxMonoidal.δ_natural_assoc H (eG A).inv (eG B).inv]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
    rw [← he A, ← he B]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_map_assoc]
    rw [← MonoidalCategory.tensorHom_comp_tensorHom (c.hom.app (M A)) (c.hom.app (M B))
      (eC A).inv (eC B).inv]
    rw [cancel_epi (eD (A ⊗ B)).hom]
    change H.map (Functor.OplaxMonoidal.δ K (M A) (M B)) ≫
        Functor.OplaxMonoidal.δ H (K.obj (M A)) (K.obj (M B)) ≫
          (c.hom.app (M A) ⊗ₘ c.hom.app (M B)) ≫ ((eC A).inv ⊗ₘ (eC B).inv) =
      c.hom.app (M A ⊗ M B) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (a ≫ b)) (M A) (M B) ≫
          ((eC A).inv ⊗ₘ (eC B).inv)
    simp only [← Category.assoc]
    rw [cancel_mono ((eC A).inv ⊗ₘ (eC B).inv)]
    rw [← cancel_epi (c.inv.app (M A ⊗ M B))]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    exact (Scheme.Modules.pullback_comp_δ a b (M A) (M B)).symm
  have hmono_fin :
      Functor.OplaxMonoidal.δ
          (FiniteLocallyFreeSheaf.pullback b ⋙ FiniteLocallyFreeSheaf.pullback a) A B ≫
        ((FiniteLocallyFreeSheaf.pullbackComp a b).hom.app A ⊗ₘ
          (FiniteLocallyFreeSheaf.pullbackComp a b).hom.app B) =
      (FiniteLocallyFreeSheaf.pullbackComp a b).hom.app (A ⊗ B) ≫
        Functor.OplaxMonoidal.δ (FiniteLocallyFreeSheaf.pullback (a ≫ b)) A B := by
    apply ObjectProperty.hom_ext
    simpa [finiteLocallyFree_pullback_delta_hom, H, K, M, G, S, C, eS, eG, eD, eC,
      eT, c, ObjectProperty.tensorObj_obj, Category.assoc, Category.id_comp, Functor.map_comp,
      Functor.OplaxMonoidal.comp_δ, eqToHom_refl, eqToHom_map, eqToHom_trans_assoc] using
        htransport
  have hcoh :
      Functor.OplaxMonoidal.δ (FiniteLocallyFreeSheaf.pullback (a ≫ b)) A B =
        (FiniteLocallyFreeSheaf.pullbackComp a b).inv.app (A ⊗ B) ≫
          Functor.OplaxMonoidal.δ
              (FiniteLocallyFreeSheaf.pullback b ⋙ FiniteLocallyFreeSheaf.pullback a) A B ≫
            ((FiniteLocallyFreeSheaf.pullbackComp a b).hom.app A ⊗ₘ
              (FiniteLocallyFreeSheaf.pullbackComp a b).hom.app B) := by
    calc
      _ = (FiniteLocallyFreeSheaf.pullbackComp a b).inv.app (A ⊗ B) ≫
            (FiniteLocallyFreeSheaf.pullbackComp a b).hom.app (A ⊗ B) ≫
              Functor.OplaxMonoidal.δ (FiniteLocallyFreeSheaf.pullback (a ≫ b)) A B := by
          simp
      _ = _ := by rw [← hmono_fin]
  apply Iso.ext
  simpa [pb, Functor.OplaxMonoidal.comp_δ, Category.assoc] using hcoh

end HodgeAtoms.Stack
