module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u w

/-- A right adjoint of left tensoring with a cochain complex of sheaves of modules sends
null-homotopic maps to null-homotopic maps. -/
@[blueprint "cochain_internal_hom_homotopy"]
theorem cochainInternalHomHomotopy
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    {H : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
    (adj : tensorLeft P ⊣ H)
    {X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : X ⟶ Y)
    (h : Homotopy f 0) : Nonempty (Homotopy (H.map f) 0) := by
  let L := tensorLeft P
  let A := H.obj X
  let K := HomologicalComplex.homotopyCofiber (𝟙 A)
  let i : A ⟶ K := HomologicalComplex.homotopyCofiber.inr (𝟙 A)
  have hi : Homotopy i 0 := by
    simpa only [Category.id_comp] using
      HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 A)
        (fun j => ⟨j - 1, by simp [ComplexShape.up]⟩)
  -- Tensoring the cone inclusion gives a split injection in every degree.
  have hs : ∃ s : ∀ n, (L.obj K).X n ⟶ (L.obj A).X n,
      ∀ n, (L.map i).f n ≫ s n = 𝟙 _ := by
    let T := curriedTensor (SheafOfModules.{u} (ringCatSheaf R))
    let c := ComplexShape.up ℤ
    let r (q : ℤ) : K.X q ⟶ A.X q :=
      HomologicalComplex.homotopyCofiber.sndX (𝟙 A) q
    have hr (q : ℤ) : i.f q ≫ r q = 𝟙 _ :=
      HomologicalComplex.homotopyCofiber.inrX_sndX (𝟙 A) q
    refine ⟨fun n => HomologicalComplex.mapBifunctorDesc
      (K₁ := P) (K₂ := K) (F := T) (c := c) (j := n)
      (fun p q hpq => (T.obj (P.X p)).map (r q) ≫
        HomologicalComplex.ιMapBifunctor P A T c p q n hpq), ?_⟩
    intro n
    change (HomologicalComplex.mapBifunctorMap (𝟙 P) i T c).f n ≫ _ = 𝟙 _
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    simp only [HomologicalComplex.ι_mapBifunctorMap_assoc,
      HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.id_f, Category.comp_id,
      ← Functor.map_comp_assoc, hr]
    rw [T.map_id, NatTrans.id_app, (T.obj (P.X p)).map_id, Category.id_comp, Category.id_comp]
  obtain ⟨s, hs⟩ := hs
  -- Extend the null-homotopy of the transpose using the degreewise retractions.
  let hf : Homotopy (adj.counit.app X ≫ f) 0 := by
    simpa only [comp_zero] using h.compLeft (adj.counit.app X)
  let γ : L.obj K ⟶ Y := Homotopy.nullHomotopicMap (fun n m => s n ≫ hf.hom n m)
  have hγ : L.map i ≫ γ = adj.counit.app X ≫ f := by
    dsimp only [γ]
    rw [Homotopy.comp_nullHomotopicMap]
    have heq : (fun n m => (L.map i).f n ≫ s n ≫ hf.hom n m) = hf.hom := by
      funext n m
      rw [← Category.assoc, hs, Category.id_comp]
    rw [heq]
    simpa only [sub_zero] using hf.sub_eq_nullHomotopicMap.symm
  let g : K ⟶ H.obj Y := adj.homEquiv K Y γ
  have hg : i ≫ g = H.map f := by
    rw [← adj.homEquiv_naturality_left i γ, hγ, adj.homEquiv_naturality_right]
    change adj.homEquiv (H.obj X) X (adj.counit.app X) ≫ H.map f = H.map f
    rw [← adj.homEquiv_symm_id X, Equiv.apply_symm_apply, Category.id_comp]
  exact ⟨by simpa only [hg, zero_comp] using hi.compRight g⟩

end HodgeAtoms
