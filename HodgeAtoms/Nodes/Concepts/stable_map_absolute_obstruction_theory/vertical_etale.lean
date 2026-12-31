module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_product
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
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

/-- In an étale product chart of the target the pulled back map from
absolute to relative cotangents admits a section. -/
theorem relativeDmCotangentDescent_split_etale
    {Y T X B U S : Scheme.{u}}
    (hY : IsDeligneMumford (schemeStack Y)) (hT : IsDeligneMumford (schemeStack T))
    (hX : IsDeligneMumford (schemeStack X))
    (hB : IsAlgebraicStack (schemeStack B)) (hU : IsAlgebraicStack (schemeStack U))
    (hS : IsAlgebraicStack (schemeStack S))
    (p : St(Y) ⟶ St(B)) (f : St(Y) ⟶ St(S)) (b : St(B) ⟶ St(S))
    (p' : St(T) ⟶ St(U)) (f' : St(T) ⟶ St(S)) (b' : St(U) ⟶ St(S))
    (t : St(T) ⟶ St(Y)) (u₀ : St(U) ⟶ St(B))
    (g : St(X) ⟶ St(S)) (r : St(T) ⟶ St(X))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hu : IsRepresentableWith (HoldsViaSome @Flat) u₀)
    (hb : IsRepresentableWith (HoldsViaSome @Flat) b')
    (sq : TwoCartesianSquareAt p u₀ t p') (prod : TwoCartesianSquareAt g b' r p')
    (e : 𝟙 St(Y) ≫ f ≅ p ≫ b) (e' : 𝟙 St(T) ≫ f' ≅ p' ≫ b')
    (α : t ≫ f ≅ f' ≫ 𝟙 St(S)) (β : u₀ ≫ b ≅ b' ≫ 𝟙 St(S))
    (A : RelativeDmCotangentPresentation g)
    (F : RelativeDmCotangentPresentation f) (P : RelativeDmCotangentPresentation p)
    (F' : RelativeDmCotangentPresentation f') (P' : RelativeDmCotangentPresentation p') :
    IsSplitEpi ((dmStackDerivedPullback t hY hT).map
      (RelativeDmCotangentDescent hY hY hS hB f p (𝟙 St(Y)) b e F P).val) := by
  have split := relativeDmCotangentDescent_split_of_product hT hX hU hS p' f' g r b'
    hb prod e' A F' P'
  have he := isIso_descent_etale_of_comp_eq hY hT hS f f' t ht
    (hom_schemeStack_eq_of_iso (α ≪≫ Bicategory.rightUnitor f')) α F F'
  have hi := isIso_cotangentDescent_of_cartesianSquareAt hY hT hB hU p p' u₀ t hu sq
    (cartesianSquareCell sq) rfl P P'
  have uniq {a d : St(T) ⟶ St(S)} (s v : a ≅ d) : s = v := by
    apply Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack a d).elim _ _
  have eq := relativeDmCotangentDescent_comp_eq_comp hY hY hT hT hS hB hS hU
    (e₁ := e) (e₁' := cartesianSquareCell sq) (e₂ := α) (e₂' := e')
    (Bicategory.rightUnitor t ≪≫ (Bicategory.leftUnitor t).symm) β (uniq _ _) F P F' P'
  have aux {C : Type (u + 2)} [Category.{u + 1} C] {J K L M N O Q : C}
      {a : J ⟶ K} {c : K ⟶ L} {d : L ⟶ M} {i : J ⟶ N} {j : N ⟶ O}
      {w : O ⟶ Q} {z : Q ⟶ M} (h : a ≫ c ≫ d = i ≫ j ≫ w ≫ z)
      [IsIso d] [IsIso i] [IsIso j] [IsIso w] (hs : IsSplitEpi z) : IsSplitEpi c := by
    have : IsSplitEpi (a ≫ c ≫ d) := by rw [h]; infer_instance
    exact (TauCeti.isSplitEpi_comp_iff_of_isIso c d).mp
      (TauCeti.isSplitEpi_of_isSplitEpi_comp a _)
  exact aux eq split

end HodgeAtoms.Stack
