module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactPairPull

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory

namespace HodgeAtoms

universe u v u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {A B A' B' A'' B'' : C}

abbrev ContactPairLaw (e : 𝟙_ C ≅ A ⊗ B) (m : B ⟶ 𝟙_ C)
    (e' : 𝟙_ C ≅ A' ⊗ B') (m' : B' ⟶ 𝟙_ C)
    (j : A ≅ A') (i : B ≅ B') : Prop :=
  (i.hom ≫ m' = m) ∧ (e.hom ≫ (j.hom ⊗ₘ i.hom) = e'.hom)

theorem contactPairLaw_comp {e : 𝟙_ C ≅ A ⊗ B} {m : B ⟶ 𝟙_ C}
    {e' : 𝟙_ C ≅ A' ⊗ B'} {m' : B' ⟶ 𝟙_ C}
    {e'' : 𝟙_ C ≅ A'' ⊗ B''} {m'' : B'' ⟶ 𝟙_ C}
    {j : A ≅ A'} {i : B ≅ B'} {j' : A' ≅ A''} {i' : B' ≅ B''}
    (h : ContactPairLaw e m e' m' j i) (k : ContactPairLaw e' m' e'' m'' j' i') :
    ContactPairLaw e m e'' m'' (j ≪≫ j') (i ≪≫ i') := by
  constructor
  · rw [Iso.trans_hom, Category.assoc, k.1, h.1]
  · rw [Iso.trans_hom, Iso.trans_hom, ← tensorHom_comp_tensorHom, ← Category.assoc, h.2, k.2]

theorem contactPairLaw_pull (F : C ⥤ D) [F.Monoidal]
    {e : 𝟙_ C ≅ A ⊗ B} {m : B ⟶ 𝟙_ C} {e' : 𝟙_ C ≅ A' ⊗ B'} {m' : B' ⟶ 𝟙_ C}
    {j : A ≅ A'} {i : B ≅ B'} (h : ContactPairLaw e m e' m' j i) :
    ContactPairLaw (contactPairPull F e) (F.map m ≫ η F)
      (contactPairPull F e') (F.map m' ≫ η F) (F.mapIso j) (F.mapIso i) := by
  constructor
  · rw [Functor.mapIso_hom, ← Functor.map_comp_assoc, h.1]
  · rw [Functor.mapIso_hom, Functor.mapIso_hom, contactPairPull_map, h.2]
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id, id_whiskerRight, Category.comp_id]
      using (contactPairPull_map F e' (𝟙 A') (𝟙 B')).symm

theorem contactPairLaw_change {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]
    (c : F ≅ G) [c.hom.IsMonoidal] (e : 𝟙_ C ≅ A ⊗ B) (m : B ⟶ 𝟙_ C) :
    ContactPairLaw (contactPairPull F e) (F.map m ≫ η F)
      (contactPairPull G e) (G.map m ≫ η G) (c.app A) (c.app B) := by
  refine ⟨?_, contactPairPull_natural c.hom e⟩
  have hu : c.hom.app (𝟙_ C) ≫ η G = η F := by
    rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc, ε_η, ε_η]
  rw [Iso.app_hom, ← c.hom.naturality_assoc, hu]

end HodgeAtoms
