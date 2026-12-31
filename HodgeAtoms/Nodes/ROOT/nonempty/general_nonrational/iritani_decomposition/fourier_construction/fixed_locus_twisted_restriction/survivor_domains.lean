module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_model
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "cm(" x ")" => CoGrothendieck.map x
set_option quotPrecheck false
local notation "fam(" f "," z ")" => familyOf (cm(f).obj z).fiber
variable {Q B : StackInGroupoids.{0}} {n m : ℕ}
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} m)}
    {hS' : (markedCurveStack.{0} m).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack m,hG',hS'⟩}

/-- Compare representing lines by a natural isomorphism between their two schemes of domains. -/
theorem bigJFixed_survivor_domains (g : St[Q] ⟶ markedCurveStack n) (f : St[Q] ⟶ markedCurveStack m)
    {i : Fin n} {j : Fin m}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M)
    {A B : St[Q].CoGrothendieck ⥤ Scheme.{0}} (u : A ≅ B)
    (t : ∀ z, (fam(g,z)).space.left.obj ≅ yoneda.obj (A.obj z))
    (s : ∀ z, (fam(f,z)).space.left.obj ≅ yoneda.obj (B.obj z))
    (a : ∀ z, A.obj z ⟶ z.base) (b : ∀ z, B.obj z ⟶ z.base)
    (l : ∀ z : St[Q].CoGrothendieck, z.base ⟶ A.obj z) (r : ∀ z : St[Q].CoGrothendieck, z.base ⟶ B.obj z)
    (ht : ∀ z, (t z).hom ≫ yoneda.map (a z) = (fam(g,z)).space.hom.hom)
    (hs : ∀ z, (s z).hom ≫ yoneda.map (b z) = (fam(f,z)).space.hom.hom)
    (hl : ∀ z, ((fam(g,z)).marking i).hom ≫ (t z).hom = yoneda.map (l z))
    (hr : ∀ z, ((fam(f,z)).marking j).hom ≫ (s z).hom = yoneda.map (r z))
    (htn : ∀ {z w} (k : z ⟶ w), HodgeAtoms.markedCurveTotalMap (cm(g).map k) ≫ (t w).hom =
      (t z).hom ≫ yoneda.map (A.map k))
    (hsn : ∀ {z w} (k : z ⟶ w), HodgeAtoms.markedCurveTotalMap (cm(f).map k) ≫ (s w).hom =
      (s z).hom ≫ yoneda.map (B.map k))
    (hb : ∀ z, u.hom.app z ≫ b z = a z) (hm : ∀ z, l z ≫ u.hom.app z = r z) :
    Nonempty ((stackFiniteLocallyFree_pullback (Z := Q) f M).carrier ≅
      (stackFiniteLocallyFree_pullback (Z := Q) g L).carrier) := by
  let e := fun z => t z ≪≫ yoneda.mapIso (u.app z) ≪≫ (s z).symm
  have he (z) : (e z).hom ≫ (s z).hom = (t z).hom ≫ yoneda.map (u.hom.app z) := by
    simp [e]
  refine bigJFixed_survivor_model g f hL hM e ?_ ?_ ?_
  · intro z
    erw [← hs, ← Category.assoc, he, Category.assoc, ← yoneda.map_comp, hb, ht]
  · intro z
    have aux {A B C : Scheme.{0}} {X Y : Scheme.{0}ᵒᵖ ⥤ Type}
        (t : X ≅ yoneda.obj A) (s : Y ≅ yoneda.obj B) (e : X ≅ Y)
        (l : C ⟶ A) (r : C ⟶ B) (u : A ⟶ B) (a : yoneda.obj C ⟶ X) (b : yoneda.obj C ⟶ Y)
        (hl : a ≫ t.hom = yoneda.map l) (hr : b ≫ s.hom = yoneda.map r)
        (he : e.hom ≫ s.hom = t.hom ≫ yoneda.map u) (hm : l ≫ u = r) :
        a ≫ e.hom = b := by
      apply (cancel_mono s.hom).mp
      rw [Category.assoc, he, ← Category.assoc, hl, ← yoneda.map_comp, hm, hr]
    exact aux (t z) (s z) (e z) (l z) (r z) _ _ _ (hl z) (hr z) (he z) (hm z)
  · intro z w k
    have aux {A B C D : Scheme.{0}} {X Y X' Y' : Scheme.{0}ᵒᵖ ⥤ Type}
        (t : X ≅ yoneda.obj A) (s : Y ≅ yoneda.obj B)
        (t' : X' ≅ yoneda.obj C) (s' : Y' ≅ yoneda.obj D)
        (e : X ≅ Y) (e' : X' ≅ Y')
        (i : A ⟶ B) (j : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D) (l : X ⟶ X') (r : Y ⟶ Y')
        (he : e.hom ≫ s.hom = t.hom ≫ yoneda.map i)
        (he' : e'.hom ≫ s'.hom = t'.hom ≫ yoneda.map j)
        (hl : l ≫ t'.hom = t.hom ≫ yoneda.map a)
        (hr : r ≫ s'.hom = s.hom ≫ yoneda.map b) (hn : a ≫ j = i ≫ b) :
        l ≫ e'.hom = e.hom ≫ r := by
      apply (cancel_mono s'.hom).mp
      rw [Category.assoc, he', ← Category.assoc, hl, Category.assoc, ← yoneda.map_comp,
        hn, Category.assoc e.hom, hr, ← Category.assoc e.hom, he, Category.assoc, ← yoneda.map_comp]
    exact aux (t z) (s z) (t w) (s w) (e z) (e w) _ _ _ _ _ _ (he z) (he w)
      (htn k) (hsn k) (u.hom.naturality k)

end HodgeAtoms.Stack
