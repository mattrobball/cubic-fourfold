module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
import all HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
import all HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]

/-- A change of marking and the corresponding conjugation of descent preserve the presentation square. -/
theorem presentationSquare_remark
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K L : DerivedCategory (DifferentialStackModules X)}
    (D : EquivariantActionGroupoidDescent S G hX act K hP hpD hT htD)
    (D' : EquivariantActionGroupoidDescent S G hX act L hP hpD hT htD)
    (e : L ≅ K) (P : GlobalTwoTermPresentation X hX L)
    (lin : EquivariantTwoTermLinearization S G hX act K { P with iso := P.iso ≪≫ e } hP)
    (he : D'.descentIso =
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e ≪≫
        D.descentIso ≪≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          act.smul hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e.symm)
    (hs : lin.PresentationSquare S G hX hpD D) :
    let lin' : EquivariantTwoTermLinearization S G hX act L P hP :=
      ⟨lin.hTriple, lin.linNeg, lin.linZero, lin.lin_differential⟩
    lin'.PresentationSquare S G hX hpD D' := by
  intro lin'
  rw [EquivariantTwoTermLinearization.PresentationSquare_iff] at hs ⊢
  dsimp only at hs ⊢
  rw [he]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, id_eq, Category.assoc, dmStackDerivedPullback] at hs ⊢
  exact hs

/-- Package a marked obstruction arrow and a compatible linearized resolution as an
equivariant perfect obstruction theory, retaining its original marking. -/
theorem equivariantPOT_of_markedPresentationWithDescent
    {X Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom)
    (A : RelativeDmCotangentPresentation f)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ A.cotangentObject hX hY)
    [IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)]
    {hT : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (D : EquivariantActionGroupoidDescent S G hX actX K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (he : ∀ B : RelativeDmCotangentPresentation m.onProduct,
      IsEquivariantDerivedHom hX actX D (dmCotangentActionDescent m hX hY hGX hGY A B hFlat hT) φ)
    (P : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX actX K P hGX)
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) D) :
    ∃ (pot : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
      (marked : pot.underlying.presentation = A) (j : pot.E ≅ K),
      pot.underlying.morphism ≫ eqToHom (congrArg
        (fun a : RelativeDmCotangentPresentation f => a.cotangentObject hX hY) marked) =
        j.hom ≫ φ ∧ IsEquivariantDerivedHom hX actX pot.sourceDescent D j.hom := by
  obtain ⟨E, h, j, hj, hP⟩ := twoTermPresentation_of_double hX hY A P φ
  subst P
  subst A
  rw [eqToHom_refl, Category.comp_id] at hj
  obtain ⟨D', he'⟩ := exists_transportedDescent hX actX D j
  let lin' : EquivariantTwoTermLinearization S G hX actX
      (DerivedCategory.Q.obj E.resolution) E.twoTermPresentation hGX :=
    ⟨lin.hTriple, lin.linNeg, lin.linZero, lin.lin_differential⟩
  have hs' := presentationSquare_remark hX actX D D' j E.twoTermPresentation lin he' hs
  refine ⟨⟨E, lin', D', hs', ?_⟩, rfl, j, ?_, ?_⟩
  · intro B
    have hb := he B
    rw [isEquivariantDerivedHom_iff] at hb ⊢
    rw [hj, he']
    simp only [Functor.map_comp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [hb, ← Functor.map_comp_assoc, j.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · dsimp only [EquivariantPerfectObstructionTheory.E]
    rw [eqToHom_refl, Category.comp_id, hj]

  · change IsEquivariantDerivedHom hX actX D' D j.hom
    rw [isEquivariantDerivedHom_iff, he']
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ← Functor.map_comp, j.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Package a marked obstruction arrow and a compatible linearized resolution as an
equivariant perfect obstruction theory, retaining its original marking. -/
theorem equivariantPOT_of_markedPresentation
    {X Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom)
    (A : RelativeDmCotangentPresentation f)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ A.cotangentObject hX hY)
    [IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)]
    {hT : IsDeligneMumford (tripDom (G := G) X.toBase)}
    (D : EquivariantActionGroupoidDescent S G hX actX K hGX (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _))
    (he : ∀ B : RelativeDmCotangentPresentation m.onProduct,
      IsEquivariantDerivedHom hX actX D (dmCotangentActionDescent m hX hY hGX hGY A B hFlat hT) φ)
    (P : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX actX K P hGX)
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) D) :
    ∃ (pot : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
      (marked : pot.underlying.presentation = A) (j : pot.E ≅ K),
      pot.underlying.morphism ≫ eqToHom (congrArg
        (fun a : RelativeDmCotangentPresentation f => a.cotangentObject hX hY) marked) =
        j.hom ≫ φ := by
  obtain ⟨E, hE, j, hj, _⟩ := equivariantPOT_of_markedPresentationWithDescent
    m hX hY hGX hGY hFlat A φ D he P lin hs
  exact ⟨E, hE, j, hj⟩

end HodgeAtoms
