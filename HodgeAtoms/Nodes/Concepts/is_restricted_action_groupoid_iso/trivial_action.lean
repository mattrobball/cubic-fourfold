module

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.derived_descent_restriction

/-!
# Restriction of descent isomorphisms between trivial actions

When both action maps are equal to the projections, the action cell of a restriction can be taken to
be the projection cell. The unit law then restricts, and the automorphism of the pullback given by
the restricted descent isomorphism is the pullback of the original automorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {F X TF TX : StackInGroupoids.{u}}
  (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
  {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}

/-- The projection cell read as an action cell, when the action maps equal the projections. -/
theorem exists_trivialActionCell (E : a = p) (E' : a' = p')
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p))
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
    (hTF : IsDeligneMumford TF) (K : DerivedCategory (DifferentialStackModules X)) :
    ∃ after : Cell(TF, X; a'.vcomp i, h.vcomp a),
      (∀ δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K,
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ).hom ≫
            (dmStackDerivedPullbackEqualityAppIso a' p' E' hF hTF
              ((dmStackDerivedPullback i hX hF).obj K)).hom =
          (dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF).hom.app K ≫
            (dmStackDerivedPullback h hTX hTF).map
              (δ.hom ≫ (dmStackDerivedPullbackEqualityAppIso a p E hX hTX K).hom) ≫
            (dmDerivedPullbackSquareOfTwoCell i p' p h before hX hF hTX hTF).inv.app K) ∧
      ∀ {uF : StackInGroupoids.Hom F TF} {uX : StackInGroupoids.Hom X TX}
        (_ : Cell(F, TX; uF.vcomp h, i.vcomp uX))
        (Hp : uX.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
        (Ha : uX.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
        (Ep : uF.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
        (Ea : uF.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
        (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K),
        (dmStackDerivedPullback uX hTX hX).mapIso δ =
          dmDerivedUnitIso hX hTX inferInstance inferInstance Hp Ha K →
        (dmStackDerivedPullback uF hTF hF).mapIso
            (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) =
          dmDerivedUnitIso hF hTF inferInstance inferInstance Ep Ea
            ((dmStackDerivedPullback i hX hF).obj K) := by
  subst E E'
  refine ⟨before, fun δ => ?_, fun cu Hp Ha Ep Ea δ hδ => ?_⟩
  · rw [dmStackDerivedPullbackEqualityAppIso_rfl, dmStackDerivedPullbackEqualityAppIso_rfl,
      fixedObstructionDescentIso_def]
    simp only [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      Iso.symm_hom, Iso.app_inv]
  · refine fixedObstructionDescentIso_unit i h _ _ _ _ before before hX hF hTX hTF cu Hp Ha Ep Ea
      ?_ K δ hδ
    rw [eqToIso_refl]
    exact (Iso.refl_trans _).symm

/-- An endomorphism of a pullback obtained by restricting an endomorphism `v` acts on the pullback of
a map as `t` does, when `v` acts on the map as `s` does and `s` restricts to `t`. -/
theorem restricted_endomorphism_comp {A B : Type*} [Category* A] [Category* B] {G₁ G₂ : A ⥤ B}
    (e : G₁ ≅ G₂) {J K : A} (f : J ⟶ K) (s v : G₂.obj K ⟶ G₂.obj K) (t : ∀ M : B, M ⟶ M)
    (ht : ∀ {M N : B} (g : M ⟶ N), t M ≫ g = g ≫ t N) (hs : s = t (G₂.obj K))
    (h : G₂.map f ≫ v = G₂.map f ≫ s) :
    G₁.map f ≫ e.hom.app K ≫ v ≫ e.inv.app K = G₁.map f ≫ t (G₁.obj K) := by
  rw [e.hom.naturality_assoc, reassoc_of% h, hs, ht (e.inv.app K), ← e.hom.naturality_assoc,
    Iso.hom_inv_id_app_assoc]

end HodgeAtoms
