module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_map
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {X Y P Q P' Q' : Scheme.{u}}
  {p : P ⟶ X} {q : Q ⟶ X} {p' : P' ⟶ Y} {q' : Q' ⟶ Y}
  {c : ∀ {Z : Scheme.{u}} (a b : Z ⟶ P), a ≫ p = b ≫ p → Γ(Z, ⊤)ˣ}
  {d : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Q), a ≫ q = b ≫ q → Γ(Z, ⊤)ˣ}
  {c' : ∀ {Z : Scheme.{u}} (a b : Z ⟶ P'), a ≫ p' = b ≫ p' → Γ(Z, ⊤)ˣ}
  {d' : ∀ {Z : Scheme.{u}} (a b : Z ⟶ Q'), a ≫ q' = b ≫ q' → Γ(Z, ⊤)ˣ}

/-- A map of covers over the identity which respects the cocycles induces an
isomorphism of the descended lines, acting on coordinates by pullback. -/
theorem cocycleLine_iso_over_id [IsAffineHom p] [Flat p] [Surjective p]
    (A : CocycleLine p c) (B : CocycleLine q d) (u : P ⟶ Q) (hu : u ≫ q = p)
    (hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ P) (h : a ≫ p = b ≫ p),
      (c a b h).val = (d (a ≫ u) (b ≫ u) (by rw [Category.assoc, Category.assoc, hu, h])).val) :
    ∃ e : B.line ≅ A.line, ∀ (U : X.Opens) (s : Γ(B.line.obj, U))
      (h : p ⁻¹ᵁ U ≤ u ⁻¹ᵁ (q ⁻¹ᵁ U)),
      lineCoord A.triv U _ le_rfl (e.hom.hom.app U s) =
        u.appLE _ _ h (lineCoord B.triv U _ le_rfl s) := by
  obtain ⟨e, he⟩ := exists_cocycleLine_iso B A (𝟙 X) u
    (hu.trans (Category.comp_id p).symm) hc
  refine ⟨ObjectProperty.isoMk _ (((Scheme.Modules.pullbackId X).app B.line.obj).symm ≪≫ e),
    fun U s h => ?_⟩
  have hi : ((Scheme.Modules.pullbackId X).inv.app B.line.obj).app U s =
      (𝟙 X : X ⟶ X).pullbackSectionsLE B.line.obj U U le_rfl s := by
    have hs := (congrArg (((Scheme.Modules.pullbackId X).hom.app B.line.obj).app U)
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) B.line.obj U s)).trans
      (Scheme.Hom.pullbackSections_id B.line.obj U s)
    exact (congrArg (((Scheme.Modules.pullbackId X).inv.app B.line.obj).app U) hs.symm).trans
      (congrArg (fun f => (Scheme.Modules.Hom.app f U)
        ((𝟙 X : X ⟶ X).pullbackSectionsLE B.line.obj U U le_rfl s))
        ((Scheme.Modules.pullbackId X).hom_inv_id_app B.line.obj))
  change lineCoord A.triv U _ le_rfl (e.hom.app U
    (((Scheme.Modules.pullbackId X).inv.app B.line.obj).app U s)) = _
  rw [hi]
  exact he U s _ le_rfl h

/-- A commuting square of maps of covers gives a commuting square of line maps
when all four maps act on coordinates by pullback. -/
theorem cocycleLine_iso_square [IsAffineHom p'] [Flat p'] [Surjective p']
    (A : CocycleLine p c) (B : CocycleLine q d)
    (A' : CocycleLine p' c') (B' : CocycleLine q' d')
    (g : Y ⟶ X) (u : P ⟶ Q) (v : P' ⟶ Q') (a : P' ⟶ P) (b : Q' ⟶ Q)
    (hu : u ≫ q = p) (hv : v ≫ q' = p') (ha : a ≫ p = p' ≫ g) (hb : b ≫ q = q' ≫ g)
    (hsq : a ≫ u = v ≫ b)
    (e : B.line ≅ A.line) (e' : B'.line ≅ A'.line)
    (t : (Scheme.Modules.pullback g).obj A.line.obj ≅ A'.line.obj)
    (w : (Scheme.Modules.pullback g).obj B.line.obj ≅ B'.line.obj)
    (he : ∀ (U : X.Opens) (s : Γ(B.line.obj, U)) (h : p ⁻¹ᵁ U ≤ u ⁻¹ᵁ (q ⁻¹ᵁ U)),
      lineCoord A.triv U _ le_rfl (e.hom.hom.app U s) =
        u.appLE _ _ h (lineCoord B.triv U _ le_rfl s))
    (he' : ∀ (U : Y.Opens) (s : Γ(B'.line.obj, U)) (h : p' ⁻¹ᵁ U ≤ v ⁻¹ᵁ (q' ⁻¹ᵁ U)),
      lineCoord A'.triv U _ le_rfl (e'.hom.hom.app U s) =
        v.appLE _ _ h (lineCoord B'.triv U _ le_rfl s))
    (ht : ∀ (U : X.Opens) (s : Γ(A.line.obj, U))
      (h : p' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U)),
      lineCoord A'.triv (g ⁻¹ᵁ U) _ le_rfl
        (t.hom.app _ (g.pullbackSectionsLE A.line.obj U (g ⁻¹ᵁ U) le_rfl s)) =
        a.appLE _ _ h (lineCoord A.triv U _ le_rfl s))
    (hw : ∀ (U : X.Opens) (s : Γ(B.line.obj, U))
      (h : q' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U)),
      lineCoord B'.triv (g ⁻¹ᵁ U) _ le_rfl
        (w.hom.app _ (g.pullbackSectionsLE B.line.obj U (g ⁻¹ᵁ U) le_rfl s)) =
        b.appLE _ _ h (lineCoord B.triv U _ le_rfl s)) :
    (Scheme.Modules.pullback g).map e.hom.hom ≫ t.hom = w.hom ≫ e'.hom.hom := by
  have hM := ((FiniteLocallyFreeSheaf.pullback g).obj B.line).property
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hM
  refine cocycleLine_hom_ext A' g hM (fun U s => ?_)
  have hau : p' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ a ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    change (p' ≫ g) ⁻¹ᵁ U ≤ (a ≫ p) ⁻¹ᵁ U
    rw [ha]
  have hbu : q' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    change (q' ≫ g) ⁻¹ᵁ U ≤ (b ≫ q) ⁻¹ᵁ U
    rw [hb]
  have huu : p ⁻¹ᵁ U ≤ u ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    change p ⁻¹ᵁ U ≤ (u ≫ q) ⁻¹ᵁ U
    rw [hu]
  have hvu : p' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ v ⁻¹ᵁ (q' ⁻¹ᵁ (g ⁻¹ᵁ U)) := by
    change p' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ (v ≫ q') ⁻¹ᵁ (g ⁻¹ᵁ U)
    rw [hv]
  have hn := Scheme.Hom.pullbackSectionsLE_naturality g B.line.obj U (g ⁻¹ᵁ U) le_rfl e.hom.hom s
  refine (congrArg (fun z => lineCoord A'.triv (g ⁻¹ᵁ U) _ le_rfl
    (t.hom.app (g ⁻¹ᵁ U) z)) hn).trans ?_
  refine (ht U _ hau).trans ?_
  refine Eq.trans ?_ (he' (g ⁻¹ᵁ U)
    (w.hom.app _ (g.pullbackSectionsLE B.line.obj U (g ⁻¹ᵁ U) le_rfl s)) hvu).symm
  rw [he U s huu, hw U s hbu, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun f : Γ(Q, q ⁻¹ᵁ U) ⟶ Γ(P', p' ⁻¹ᵁ (g ⁻¹ᵁ U)) =>
    f (lineCoord B.triv U _ le_rfl s)) (Stacks.Smooth.appLE_congr hsq _ _)


/-- Transport a square of sheaf maps through the finite locally free pullback identifications. -/
theorem flf_iso_square_of_module_square {X Y : Scheme.{u}} (g : Y ⟶ X)
    {A B : FiniteLocallyFreeSheaf X} {A' B' : FiniteLocallyFreeSheaf Y}
    (e : B ≅ A) (e' : B' ≅ A')
    (t : (Scheme.Modules.pullback g).obj A.obj ≅ A'.obj)
    (w : (Scheme.Modules.pullback g).obj B.obj ≅ B'.obj)
    (h : (Scheme.Modules.pullback g).map e.hom.hom ≫ t.hom = w.hom ≫ e'.hom.hom) :
    (FiniteLocallyFreeSheaf.pullback g).mapIso e ≪≫
        ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g A) ≪≫ t) =
      ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g B) ≪≫ w) ≪≫ e' := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  change ((FiniteLocallyFreeSheaf.pullback g).map e.hom).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g A) ≫ t.hom =
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g B) ≫ w.hom) ≫ e'.hom.hom
  rw [FiniteLocallyFreeSheaf.pullback_map_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h]

/-- Transport a naturality square along two changes of presentation. -/
theorem iso_square_change_presentation {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B M N : C} {A' B' M' N' : D}
    (i : M ≅ A) (j : N ≅ B) (i' : M' ≅ A') (j' : N' ≅ B')
    (e : B ≅ A) (e' : B' ≅ A')
    (m : F.obj M ≅ M') (n : F.obj N ≅ N') (a : F.obj A ≅ A') (b : F.obj B ≅ B')
    (hi : F.mapIso i ≪≫ a = m ≪≫ i') (hj : F.mapIso j ≪≫ b = n ≪≫ j')
    (he : F.mapIso e ≪≫ a = b ≪≫ e') :
    F.mapIso (j ≪≫ e ≪≫ i.symm) ≪≫ m = n ≪≫ j' ≪≫ e' ≪≫ i'.symm := by
  have h1 := congrArg Iso.hom hi
  have h2 := congrArg Iso.hom hj
  have h3 := congrArg Iso.hom he
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h1 h2 h3
  apply Iso.ext
  apply (cancel_mono i'.hom).mp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h1, ← Category.assoc (F.map i.inv), ← Functor.map_comp, Iso.inv_hom_id,
    F.map_id, Category.id_comp, h3, ← Category.assoc, h2, Category.assoc]

end HodgeAtoms.Stack
