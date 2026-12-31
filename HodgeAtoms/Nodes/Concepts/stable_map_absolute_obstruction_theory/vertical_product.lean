module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import TauCeti.CategoryTheory.IrreducibleMorphism

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
local notation "St(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- On a product over a flat base the map from absolute to relative
cotangents is split by the other projection. -/
theorem relativeDmCotangentDescent_split_of_product
    {Y X B S : Scheme.{u}}
    (hY : IsDeligneMumford (schemeStack Y)) (hX : IsDeligneMumford (schemeStack X))
    (hB : IsAlgebraicStack (schemeStack B)) (hS : IsAlgebraicStack (schemeStack S))
    (p : St(Y) ⟶ St(B)) (f : St(Y) ⟶ St(S)) (g : St(X) ⟶ St(S))
    (r : St(Y) ⟶ St(X)) (b : St(B) ⟶ St(S))
    (hb : IsRepresentableWith (HoldsViaSome @Flat) b)
    (sq : TwoCartesianSquareAt g b r p)
    (e : 𝟙 St(Y) ≫ f ≅ p ≫ b)
    (A : RelativeDmCotangentPresentation g)
    (F : RelativeDmCotangentPresentation f)
    (P : RelativeDmCotangentPresentation p) :
    IsSplitEpi (RelativeDmCotangentDescent hY hY hS hB f p (𝟙 St(Y)) b e F P).val := by
  have E := hom_schemeStack_eq_of_iso (cartesianSquareCell sq)
  have E' := hom_schemeStack_eq_of_iso e
  have E₀ : r ≫ g = f ≫ 𝟙 St(S) :=
    hom_schemeStack_eq_of_iso (cartesianSquareCell sq ≪≫ e.symm ≪≫
      Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm)
  have H : 𝟙 St(Y) ≫ r = r := hom_schemeStack_eq_of_iso (Bicategory.leftUnitor r)
  have K : b ≫ 𝟙 St(S) = b := hom_schemeStack_eq_of_iso (Bicategory.rightUnitor b)
  have uniq {a d : St(Y) ⟶ St(S)} (s t : a ≅ d) : s = t := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack a d).elim _ _
  have hi := isIso_cotangentDescent_of_cartesianSquareAt hX hY hS hB g p b r hb sq
    (eqToIso E) (uniq _ _) A P
  have hc := isIso_relativeDmCotangentDescent_comp hX hY hY hS hS hB E₀ E' E H K A F P hi
  rw [uniq e (eqToIso E')]
  exact TauCeti.isSplitEpi_of_isSplitEpi_comp
    ((dmStackDerivedPullback (𝟙 St(Y)) hY hY).map
      (RelativeDmCotangentDescent hX hY hS hS g f r (𝟙 St(S)) (eqToIso E₀) A F).val) _

end HodgeAtoms.Stack
