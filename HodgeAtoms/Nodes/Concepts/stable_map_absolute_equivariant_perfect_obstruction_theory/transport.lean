module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.dmDerivedPullbackSquareIso_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory

/-- The section comparison commutes with morphisms of complexes. -/
theorem dmDerivedPullbackSectionIso_naturality
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u+1} (DifferentialStackModules Y)]
    {d : StackInGroupoids.Hom X Y} {g : StackInGroupoids.Hom Y X}
    (h : d.vcomp g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {U V : DerivedCategory (DifferentialStackModules X)} (f : U ⟶ V) :
    (dmStackDerivedPullback d hY hX).map ((dmStackDerivedPullback g hX hY).map f) ≫
        (dmDerivedPullbackSectionIso hX hY h V).hom =
      (dmDerivedPullbackSectionIso hX hY h U).hom ≫ f := by
  let a := dmDerivedPullbackCompIso g d hX hY hX
  apply (cancel_epi (a.hom.app U)).mp
  have ha := a.hom.naturality f
  simp only [Functor.comp_map] at ha
  rw [← Category.assoc, ← ha, Category.assoc, dmDerivedPullbackSectionIso_hom,
    ← Category.assoc, dmStackDerivedPullbackEqualityAppIso_naturality,
    Category.assoc, (dmDerivedPullbackIdentityIso X hX).hom.naturality,
    ← Category.assoc (a.hom.app U), dmDerivedPullbackSectionIso_hom, Category.assoc]
  rfl

/-- The cocycle equation is preserved by an isomorphism of the underlying object. -/
theorem dmDerivedCocycleIso_conj
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hP : IsDeligneMumford Y) (hT : IsDeligneMumford Z)
    [HasDerivedCategory.{u+1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u+1} (DifferentialStackModules Z)]
    {p a : StackInGroupoids.Hom Y X} {q m b : StackInGroupoids.Hom Z Y}
    (hm₀ : m.vcomp p = q.vcomp p) (hb₀ : q.vcomp a = b.vcomp p)
    (ha₀ : b.vcomp a = m.vcomp a)
    {K L : DerivedCategory (DifferentialStackModules X)} (e : L ≅ K)
    (θ : (dmStackDerivedPullback p hX hP).obj K ≅ (dmStackDerivedPullback a hX hP).obj K)
    (hd : (dmStackDerivedPullback m hP hT).mapIso θ =
      dmDerivedCocycleIso hX hP hT inferInstance inferInstance inferInstance hm₀ hb₀ ha₀ K θ) :
    let δ := (dmStackDerivedPullback p hX hP).mapIso e ≪≫ θ ≪≫
      (dmStackDerivedPullback a hX hP).mapIso e.symm
    (dmStackDerivedPullback m hP hT).mapIso δ =
      dmDerivedCocycleIso hX hP hT inferInstance inferInstance inferInstance hm₀ hb₀ ha₀ L δ := by
  intro δ
  rw [dmDerivedCocycleIso_eq] at hd ⊢
  have hm := dmDerivedPullbackSquareIso_naturality hX hP hP hT hm₀ e.hom
  have hb := dmDerivedPullbackSquareIso_naturality hX hP hP hT hb₀ e.inv
  have ha := dmDerivedPullbackSquareIso_naturality hX hP hP hT ha₀ e.inv
  apply Iso.ext
  have hh := congrArg Iso.hom hd
  simp only [δ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp] at hh ⊢
  have hinv := (((dmStackDerivedPullback p hX hP) ⋙ (dmStackDerivedPullback b hP hT)).mapIso e).inv_hom_id
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Functor.comp_map] at hinv
  rw [hh]
  simp only [Category.assoc]
  rw [reassoc_of% hm, reassoc_of% hb, ha, reassoc_of% hinv]

/-- The unit equation is preserved by an isomorphism of the underlying object. -/
theorem dmDerivedUnitIso_conj
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hP : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    [HasDerivedCategory.{u+1} (DifferentialStackModules Y)]
    (hp₀ : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha₀ : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {K L : DerivedCategory (DifferentialStackModules X)} (e : L ≅ K)
    (θ : (dmStackDerivedPullback p hX hP).obj K ≅ (dmStackDerivedPullback a hX hP).obj K)
    (hd : (dmStackDerivedPullback d hP hX).mapIso θ =
      dmDerivedUnitIso hX hP inferInstance inferInstance hp₀ ha₀ K) :
    let δ := (dmStackDerivedPullback p hX hP).mapIso e ≪≫ θ ≪≫
      (dmStackDerivedPullback a hX hP).mapIso e.symm
    (dmStackDerivedPullback d hP hX).mapIso δ =
      dmDerivedUnitIso hX hP inferInstance inferInstance hp₀ ha₀ L := by
  intro δ
  rw [dmDerivedUnitIso_eq] at hd ⊢
  have hp := dmDerivedPullbackSectionIso_naturality hX hP hp₀ e.hom
  have ha := dmDerivedPullbackSectionIso_naturality hX hP ha₀ e.inv
  apply Iso.ext
  have hh := congrArg Iso.hom hd
  simp only [δ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp] at hh ⊢
  apply (cancel_mono (dmDerivedPullbackSectionIso hX hP ha₀ L).hom).mp
  rw [hh]
  simp only [Category.assoc, ha, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hp, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Conjugate derived action descent by the marking of a new presentation. -/
theorem exists_transportedDescent
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (act : DmStackGroupAction (G := G) X toBase)
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    [hpD : HasDerivedCategory.{u+1} (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    [htD : HasDerivedCategory.{u+1} (DifferentialStackModules (tripDom (G := G) toBase))]
    {K L : @DerivedCategory (DifferentialStackModules X) _ _ (smallEtaleHasDerivedCategory X)}
    (D : @EquivariantActionGroupoidDescent S G _ X toBase hX (smallEtaleHasDerivedCategory X) act K hP hpD hT htD) (e : L ≅ K) :
    ∃ D' : @EquivariantActionGroupoidDescent S G _ X toBase hX (smallEtaleHasDerivedCategory X) act L hP hpD hT htD,
      D'.descentIso =
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e ≪≫
        D.descentIso ≪≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X act.smul hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e.symm := by
  let δ := (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e ≪≫
    D.descentIso ≪≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X act.smul hX hP (smallEtaleHasDerivedCategory X) hpD).mapIso e.symm
  refine ⟨{ quasicoherent := ?_, descentIso := δ, faceDropAction := D.faceDropAction, descentCocycle := ?_, descentUnit := ?_ }, rfl⟩
  · exact isDmSmallQcoh_of_retract hX (M := L) (K := K) D.quasicoherent e.hom e.inv e.hom_inv_id
  · have hd := D.descentCocycle
    dsimp only at hd ⊢
    rw [actionGroupoidCocycleIso_eq] at hd ⊢
    exact dmDerivedCocycleIso_conj hX hP hT _ _ _ e D.descentIso hd
  · have hd := D.descentUnit
    dsimp only at hd ⊢
    rw [actionGroupoidUnitIso_eq] at hd ⊢
    exact dmDerivedUnitIso_conj hX hP _ _ e D.descentIso hd

end HodgeAtoms
