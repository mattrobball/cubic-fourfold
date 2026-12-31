module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_tower
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.base_descent_comp
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false in
local notation "Pt(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- Transfer the cotangent action from a strict representative while retaining
its comparison map and equivariance for every absolute product presentation. -/
theorem equivariantCotangentTransport {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X B : StackOver S} {p : StackInGroupoids.Hom X.X B.X}
    {a : DmStackGroupAction (G := G) X.X X.toBase}
    {b : DmStackGroupAction (G := G) B.X B.toBase}
    {s : DmStackGroupAction (G := G) Pt(S).X Pt(S).toBase}
    (m : EquivariantDmStackMorphism X.X Pt(S).X X.toBase Pt(S).toBase X.toBase a s)
    (r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b)
    (k : EquivariantDmStackMorphism B.X Pt(S).X B.toBase Pt(S).toBase B.toBase b s)
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (hS : IsAlgebraicStack Pt(S).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G Pt(S)).X)
    (hf : Flat G.hom) (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    (g : StackInGroupoids.Hom X.X B.X)
    (ψ : 𝟙 X.X.toSchPseudofunctor ≫ g ≅ p ≫ 𝟙 B.X.toSchPseudofunctor)
    (e : 𝟙 X.X.toSchPseudofunctor ≫ X.toBase ≅ p ≫ B.toBase)
    (e' : 𝟙 (groupSchemeActionProduct G X).X.toSchPseudofunctor ≫ m.onProduct ≅
      r.onProduct ≫ k.onProduct)
    (L : RelativeDmCotangentPresentation g) (P : RelativeDmCotangentPresentation p)
    (P' : RelativeDmCotangentPresentation r.onProduct) :
    let u := dmDerivedPullbackIdentityIso X.X hX
    let i := u.inv.app (L.cotangentObject hX hB) ≫
      (RelativeDmCotangentDescent hX hX hB hB g p (𝟙 _) (𝟙 _) ψ L P).val
    ∃ d : EquivariantActionGroupoidDescent S G hX a (L.cotangentObject hX hB)
        hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _),
      IsIso i ∧ IsEquivariantDerivedHom hX a d
        (dmCotangentActionDescent (X := X) (Y := B) r hX hB hGX hGB P P' hf ht) i ∧
      ∀ (F : RelativeDmCotangentPresentation X.toBase)
        (F' : RelativeDmCotangentPresentation m.onProduct)
        (w : 𝟙 X.X.toSchPseudofunctor ≫ X.toBase ≅ g ≫ B.toBase),
        IsEquivariantDerivedHom hX a
          (dmCotangentActionDescent (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf ht) d
          (u.inv.app (F.cotangentObject hX hS) ≫
            (RelativeDmCotangentDescent hX hX hS hB X.toBase g (𝟙 _) B.toBase w F L).val) := by
  intro u i
  have hi : IsIso i := by
    have hψ := isIso_relativeDmCotangentDescent_of_equiv hX hX hB hB g p
      (𝟙 X.X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id X.X)
      (𝟙 B.X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X) ψ L P
    unfold i
    infer_instance
  let D := dmCotangentActionDescent (X := X) (Y := B) r hX hB hGX hGB P P' hf ht
  obtain ⟨d, hd⟩ := exists_transportedDescent hX a D (asIso i)
  have he : IsEquivariantDerivedHom hX a d D i := by
    rw [isEquivariantDerivedHom_iff, hd]
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, asIso_inv,
      Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id]
    rw [(dmStackDerivedPullback a.smul hX hGX).map_id, Category.comp_id]
  refine ⟨d, hi, he, ?_⟩
  intro F F' w
  have h := equivariantCotangentTower m r k hX hB hS hGX hGB hGS hf ht e e' F P F' P'
  have hc := relativeDmCotangentDescent_scheme_base_comp hX hB hS X.toBase g p
    B.toBase w ψ e F L P
  dsimp only at hc
  rw [isEquivariantDerivedHom_iff] at h he ⊢
  apply (cancel_mono ((dmStackDerivedPullback a.smul hX hGX).map i)).mp
  rw [Category.assoc, ← he, ← Functor.map_comp_assoc]
  conv_rhs => rw [Category.assoc, ← Functor.map_comp]
  unfold i u
  rw [← hc] at h
  simpa only [Category.assoc] using h

end HodgeAtoms
