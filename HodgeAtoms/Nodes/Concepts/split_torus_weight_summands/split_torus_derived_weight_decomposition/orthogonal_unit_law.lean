module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection

public noncomputable section
open CategoryTheory MonoidalCategory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false

/-- If an endomorphism on a pullback acts by scalars on a family of morphisms whose further
pullback along a section is jointly detecting and sends each scalar to the identity, then the
pulled back endomorphism is the identity. -/
theorem pullback_eq_id_of_unit_scalar {X P : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (p : StackInGroupoids.Hom P X) (u : StackInGroupoids.Hom X P)
    {H : DifferentialStackModules X}
    (α : (dmModulePullback p hX hP).obj H ⟶ (dmModulePullback p hX hP).obj H)
    {I : Type*} (e : I → (H ⟶ H))
    (m : I → (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))))
    (ha : ∀ i, α ≫ (dmModulePullback p hX hP).map (e i) =
      (dmModulePullback p hX hP).map (e i) ≫
        (λ_ ((dmModulePullback p hX hP).obj H)).inv ≫
          (m i ▷ (dmModulePullback p hX hP).obj H) ≫
          (λ_ ((dmModulePullback p hX hP).obj H)).hom)
    (hd : ∀ f g : (dmModulePullback u hP hX).obj ((dmModulePullback p hX hP).obj H) ⟶
        (dmModulePullback u hP hX).obj ((dmModulePullback p hX hP).obj H),
        (∀ i, f ≫ (dmModulePullback u hP hX).map ((dmModulePullback p hX hP).map (e i)) =
          g ≫ (dmModulePullback u hP hX).map ((dmModulePullback p hX hP).map (e i))) → f = g)
    (hu : ∀ i, (dmModulePullback u hP hX).map
        ((λ_ ((dmModulePullback p hX hP).obj H)).inv ≫
          (m i ▷ (dmModulePullback p hX hP).obj H) ≫
          (λ_ ((dmModulePullback p hX hP).obj H)).hom) =
        𝟙 ((dmModulePullback u hP hX).obj ((dmModulePullback p hX hP).obj H))) :
    (dmModulePullback u hP hX).map α =
      𝟙 ((dmModulePullback u hP hX).obj ((dmModulePullback p hX hP).obj H)) := by
  refine hd ((dmModulePullback u hP hX).map α)
    (𝟙 ((dmModulePullback u hP hX).obj ((dmModulePullback p hX hP).obj H))) fun i => ?_
  rw [Category.id_comp, ← (dmModulePullback u hP hX).map_comp, ha i,
    (dmModulePullback u hP hX).map_comp, hu i, Category.comp_id]

open scoped Classical in
/-- Abstract unit law from orthogonal weight projectors for any group scheme action whose action
morphism equals the projection and whose projection formula matches scalar endomorphisms trivial
along the unit section. -/
theorem ProjectionFormulaMatches.unitLaw_of_orthogonal {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (act : DmStackGroupAction (S := S) (G := G) X toBase)
    (hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hp : p = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (hs : act.smul = p)
    {r : ℕ}
    {pf : StackProjectionFormulaData p hX hP (groupAlgebraSheaf X r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
          (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
          (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hX hP pf m)
    {pf' : StackProjectionFormulaData p hX hP (groupAlgebraSheaf X r)} (hpf : pf = pf')
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      X.toSchPseudofunctor)) H)
    (hj : IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hP)).obj
        ((dmModulePullback p hX hP).obj H))
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (dmModulePullbackAdj p hX hP).homEquiv H ((dmModulePullback p hX hP).obj H)
          ((λ_ ((dmModulePullback p hX hP).obj H)).inv ≫
            (m i.down ▷ (dmModulePullback p hX hP).obj H) ≫
            (λ_ ((dmModulePullback p hX hP).obj H)).hom))))
    (hu : ∀ i, (dmModulePullback act.unitMap hP hX).map
        ((λ_ ((dmModulePullback p hX hP).obj H)).inv ≫
          (m i ▷ (dmModulePullback p hX hP).obj H) ≫
          (λ_ ((dmModulePullback p hX hP).obj H)).hom) =
        𝟙 ((dmModulePullback act.unitMap hP hX).obj ((dmModulePullback p hX hP).obj H)))
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0)
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP).obj H ≅
          (dmModulePullback act.smul hX hP).obj H)
    (α : (dmModulePullback p hX hP).obj H ≅ (dmModulePullback p hX hP).obj H)
    (hα : HEq l.hom α.hom)
    (he : ∀ i, e i = dmModuleWeightProjectorOfProjFormula r p hX hP pf' H hH α.hom i) :
    twoTermUnitLaw S G hX act hP l := by
  obtain ⟨ha, hd⟩ := h.weight_detection H hH hj e ho α hpf he
  refine twoTermUnitLaw_of_map_eq_id hX act hP l hs.symm hp α hα ?_
  exact pullback_eq_id_of_unit_scalar hX hP p act.unitMap α.hom e m ha (hd hX act.unitMap) hu

/-- Transporting an isomorphism `l : p^* H ≅ a^* H` along `a = p` gives an automorphism
heterogeneously equal to `l.hom` with explicit underlying morphism. -/
theorem dmModulePullback_iso_trans_heq {P X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    {p a : StackInGroupoids.Hom P X} (hs : a = p) (H : DifferentialStackModules X)
    (l : (dmModulePullback p hX hP).obj H ≅ (dmModulePullback a hX hP).obj H) :
    HEq l.hom (l ≪≫ (dmModulePullbackCongr hX hP hs).app H).hom := by
  simp only [Iso.trans_hom, Iso.app_hom, dmModulePullbackCongr_hom_app]
  exact (CategoryTheory.comp_eqToHom_heq _ _).symm

/-- The underlying morphism of `l ≪≫ (dmModulePullbackCongr hX hP hs).app H`. -/
theorem dmModulePullback_iso_trans_hom_eq {P X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    {p a : StackInGroupoids.Hom P X} (hs : a = p) (H : DifferentialStackModules X)
    (l : (dmModulePullback p hX hP).obj H ≅ (dmModulePullback a hX hP).obj H) :
    l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H =
      (l ≪≫ (dmModulePullbackCongr hX hP hs).app H).hom := by
  rfl

end HodgeAtoms
