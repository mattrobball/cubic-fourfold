module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_transport
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.strict_tower
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluate a chart comparison after identifying its outer map with the
structure morphism. -/
theorem Stack.relativeDmCotangentChangeBaseMap_cast
    {X B S : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (g : StackInGroupoids.Hom X B) (b : StackInGroupoids.Hom B S)
    (L : RelativeDmCotangentPresentation g)
    (f : StackInGroupoids.Hom X S) (eqn : f = g.vcomp b)
    (F : RelativeDmCotangentPresentation f)
    (et : (eqn ▸ F : RelativeDmCotangentPresentation (g.vcomp b)).cotangentObject hX hS =
      F.cotangentObject hX hS)
    (c : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := B)
      (eqn ▸ F : RelativeDmCotangentPresentation (g.vcomp b)) L (𝟙 X.toSchPseudofunctor) b (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp b))) :
    eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap (f := g.vcomp b) (g := g) (A := (eqn ▸ F : RelativeDmCotangentPresentation (g.vcomp b))) (G := L) b (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp b)) c hX hB hS =
      (dmDerivedPullbackIdentityIso X hX).inv.app (F.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hB f g (𝟙 _) b
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f ≪≫ (eqToIso (C := X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) eqn)) F L).val := by
  subst f
  rw [relativeDmCotangentChangeBaseMap_eq_descent]
  simp

set_option quotPrecheck false in
local notation "Pt(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- Cotangent descent for an invariant map with an isomorphic strictly
invariant representative. The comparison is fixed before the absolute charts. -/
theorem equivariantCotangentForInvariant {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X B : StackOver S} (g p : StackInGroupoids.Hom X.X B.X)
    (a : DmStackGroupAction (G := G) X.X X.toBase)
    (b : DmStackGroupAction (G := G) B.X B.toBase)
    (hb : b.smul = groupSchemeActionProjectionPseudofunctor G B)
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor)) g p) (hg : X.toBase = g.vcomp B.toBase)
    (hi : a.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor G X).vcomp p)
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (hS : IsAlgebraicStack Pt(S).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G Pt(S)).X)
    (hf : Flat G.hom) (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    (L : RelativeDmCotangentPresentation g) :
    let u := dmDerivedPullbackIdentityIso X.X hX
    let w := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫ ψ ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm
    ∃ (s : DmStackGroupAction (G := G) Pt(S).X Pt(S).toBase)
      (_hs : s.smul = groupSchemeActionProjectionPseudofunctor G Pt(S))
      (m : EquivariantDmStackMorphism X.X Pt(S).X X.toBase Pt(S).toBase X.toBase a s)
      (r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b)
      (P : RelativeDmCotangentPresentation p) (P' : RelativeDmCotangentPresentation r.onProduct)
      (d : EquivariantActionGroupoidDescent S G hX a (L.cotangentObject hX hB)
        hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _)),
      let i := u.inv.app (L.cotangentObject hX hB) ≫
        (RelativeDmCotangentDescent hX hX hB hB g p (𝟙 _) (𝟙 _) w L P).val
      IsIso i ∧ IsEquivariantDerivedHom hX a d
        (dmCotangentActionDescent (X := X) (Y := B) r hX hB hGX hGB P P' hf ht) i ∧
      ∀ (F : RelativeDmCotangentPresentation X.toBase)
        (F' : RelativeDmCotangentPresentation m.onProduct)
        (et : (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase)).cotangentObject hX hS =
          F.cotangentObject hX hS)
        (c : RelativeDmCotangentPresentationMap (X := X.X) (S := Pt(S).X) (X' := X.X) (S' := B.X)
          (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase)) L (𝟙 X.X.toSchPseudofunctor) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp B.toBase))),
        IsEquivariantDerivedHom hX a
          (dmCotangentActionDescent (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf ht) d
          (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap (f := g.vcomp B.toBase) (g := g) (A := (hg ▸ F : RelativeDmCotangentPresentation (g.vcomp B.toBase))) (G := L) B.toBase (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp B.toBase)) c hX hB hS) := by
  intro u w
  have hp : p.vcomp B.toBase = X.toBase :=
    (hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ψ.symm B.toBase)).trans hg.symm
  obtain ⟨s, hs, m, r, k, hmk⟩ := strictInvariantTower (X := X) (B := B) p a b hb hp hi
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hX hB hB.nonempty_smoothAtlas.some
  let P' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := r.onProduct) hGX hGB
    hGB.nonempty_smoothAtlas.some
  obtain ⟨d, hi', he, hall⟩ := equivariantCotangentTransport m r k hX hB hS hGX hGB hGS hf ht
    g w (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) X.toBase ≪≫ eqToIso hp.symm)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) m.onProduct ≪≫ eqToIso hmk) L P P'
  refine ⟨s, hs, m, r, P, P', d, hi', he, ?_⟩
  intro F F' et c
  rw [relativeDmCotangentChangeBaseMap_cast hX hB hS g B.toBase L X.toBase hg F et c]
  exact hall F F' _

end HodgeAtoms
