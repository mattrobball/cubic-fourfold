module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

variable {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {x y z : Z.toSchPseudofunctor.CoGrothendieck}

/-- Transition of a cartesian bundle with a specified base map, as an
isomorphism of modules on the source scheme. -/
def bigJFixed_transition (f : x ⟶ y) (b : x.base ⟶ y.base) (hb : f.base = b) :
    (Scheme.Modules.pullback b).obj (L.pullback y).obj ≅ (L.pullback x).obj := by
  subst b
  exact eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≪≫
    (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans L f)

/-- Composition of transitions after identifying their base maps. -/
theorem bigJFixed_transition_comp (f : x ⟶ y) (g : y ⟶ z)
    (a : x.base ⟶ y.base) (b : y.base ⟶ z.base) (ha : f.base = a) (hb : g.base = b) :
    (bigJFixed_transition L (f ≫ g) (a ≫ b) (congrArg₂ CategoryStruct.comp ha hb)).hom =
      (Scheme.Modules.pullbackComp a b).inv.app (L.pullback z).obj ≫
        (Scheme.Modules.pullback a).map (bigJFixed_transition L g b hb).hom ≫
        (bigJFixed_transition L f a ha).hom := by
  subst a b
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base (L.pullback z)).symm ≫
        (stackFiniteLocallyFree_trans L (f ≫ g)).hom.hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (L.pullback z).obj ≫
        (Scheme.Modules.pullback f.base).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (L.pullback z)).symm ≫
            (stackFiniteLocallyFree_trans L g).hom.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans L f).hom.hom
  have h := congrArg (fun i => i.hom.hom) (stackFiniteLocallyFree_trans_comp L f g)
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullback_map_hom] at h
  have e : ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (L.pullback z)).hom.hom =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (L.pullback z)).hom := rfl
  rw [e, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom] at h
  rw [h]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Any vertical arrow on a line acts by a unique scalar relative to
the transition of the identity. -/
theorem bigJFixed_vertical_scalar (hL : ∀ t : x.base, (L.pullback x).rank t = 1)
    (α : x ⟶ x) (hα : α.base = 𝟙 x.base) :
    ∃! r : Γ(x.base, ⊤), (bigJFixed_transition L α (𝟙 _) hα).hom =
      (bigJFixed_transition L (𝟙 x) (𝟙 _) rfl).hom ≫
        (L.pullback x).obj.globalSectionsSmul r := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible x.base (L.pullback x).obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr hL
  let e := bigJFixed_transition L (𝟙 x) (𝟙 _) rfl
  let a := bigJFixed_transition L α (𝟙 _) hα
  obtain ⟨r, hr, hu⟩ := (L.pullback x).obj.existsUnique_globalSectionsSmul_eq (e.inv ≫ a.hom)
  refine ⟨r, ?_, ?_⟩
  · change a.hom = e.hom ≫ _
    rw [hr, Iso.hom_inv_id_assoc]
  · intro t ht
    apply hu
    change a.hom = e.hom ≫ _ at ht
    rw [ht, Iso.inv_hom_id_assoc]


/-- Comparison with the transition of the underlying sheaf before
transporting its base map. -/
theorem bigJFixed_transition_hom (f : x ⟶ y) (b : x.base ⟶ y.base) (hb : f.base = b) :
    (Scheme.Modules.pullbackCongr hb).hom.app (L.pullback y).obj ≫
      (bigJFixed_transition L f b hb).hom =
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (L.pullback y)).symm ≫
      (stackFiniteLocallyFree_trans L f).hom.hom := by
  subst b
  have hcongr : Scheme.Modules.pullbackCongr (rfl : f.base = f.base) = Iso.refl _ := by
    apply Iso.ext
    simp [Scheme.Modules.pullbackCongr]
  rw [hcongr, Iso.refl_hom, CategoryTheory.NatTrans.id_app, Category.id_comp]
  rfl

/-- Identity transitions are the canonical pullback along the identity. -/
theorem bigJFixed_transition_id (w : Z.toSchPseudofunctor.CoGrothendieck) :
    (bigJFixed_transition L (𝟙 w) (𝟙 _) rfl).hom =
      (Scheme.Modules.pullbackId w.base).hom.app (L.pullback w).obj := by
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 w.base) (L.pullback w)).symm ≫
      (stackFiniteLocallyFree_trans L (𝟙 w)).hom.hom = _
  rw [stackFiniteLocallyFree_trans_id, Iso.app_hom, FiniteLocallyFreeSheaf.pullbackId_app_hom_hom,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end HodgeAtoms
