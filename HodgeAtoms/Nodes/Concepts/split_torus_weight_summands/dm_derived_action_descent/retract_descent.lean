module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.dmDerivedPullbackSquareIso_naturality
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable (hX : IsDeligneMumford X)
variable {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
variable {hTriple : IsDeligneMumford (tripDom (G := G) toBase)}

/-- Intertwining for the cocycle comparison isomorphism: a morphism compatible with two
projection-to-action isomorphisms intertwines their cocycle comparisons. -/
theorem dmDerivedCocycleIso_naturality
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDX : HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (G := G) toBase))}
    (faceDropAction :
      Pseudofunctor.StrongTrans.vcomp action.faceDrop action.smul =
        Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker)
          (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩))
    {E₁ E₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (θ₁ : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).obj E₁ ≅
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).obj E₁)
    (θ₂ : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).obj E₂ ≅
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).obj E₂)
    (f : E₁ ⟶ E₂)
    (hf : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).map f ≫ θ₂.hom =
      θ₁.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).map f) :
    (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
        hDerivedTriple).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map f) ≫
      (dmDerivedCocycleIso hX hProd hTriple hDX hDerivedProd hDerivedTriple
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) faceDropAction
        action.mul_smul.symm E₂ θ₂).hom =
    (dmDerivedCocycleIso hX hProd hTriple hDX hDerivedProd hDerivedTriple
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) faceDropAction
        action.mul_smul.symm E₁ θ₁).hom ≫
      (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
        hDerivedTriple).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd hDX hDerivedProd).map f) := by
  rw [dmDerivedCocycleIso_eq, dmDerivedCocycleIso_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  have hf0 : ∀ (d : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (groupSchemeActionProduct G ⟨X, toBase⟩).X),
      (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (tripDom (G := G) toBase) d hProd hTriple hDerivedProd hDerivedTriple).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map f) ≫
        (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (tripDom (G := G) toBase) d hProd hTriple hDerivedProd hDerivedTriple).map θ₂.hom =
      (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (tripDom (G := G) toBase) d hProd hTriple hDerivedProd hDerivedTriple).map θ₁.hom ≫
        (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (tripDom (G := G) toBase) d hProd hTriple hDerivedProd hDerivedTriple).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd hDX hDerivedProd).map f) := fun d => by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  rw [reassoc_of% (dmDerivedPullbackSquareIso_naturality hX hProd hProd hTriple _ f),
    reassoc_of% (hf0 _),
    reassoc_of% (dmDerivedPullbackSquareIso_naturality hX hProd hProd hTriple _ f),
    reassoc_of% (hf0 _),
    (dmDerivedPullbackSquareIso_naturality hX hProd hProd hTriple _ f)]

/-- Intertwining for the unit comparison isomorphism. -/
theorem dmDerivedUnitIso_naturality
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    {E₁ E₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)} (f : E₁ ⟶ E₂) :
    (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
        action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
          hDerivedProd).map f) ≫
      (dmDerivedUnitIso hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd
        action.unitMap_snd action.one_smul E₂).hom =
    (dmDerivedUnitIso hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd
        action.unitMap_snd action.one_smul E₁).hom ≫
      (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
        action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map
        ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map f) := by
  rw [dmDerivedUnitIso_eq, dmDerivedUnitIso_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (dmDerivedPullbackSectionIso_naturality hX hProd action.unitMap_snd f)]
  apply (cancel_epi (dmDerivedPullbackSectionIso hX hProd action.unitMap_snd E₁).hom).2
  have h2 := dmDerivedPullbackSectionIso_naturality hX hProd action.one_smul f
  apply (cancel_epi (dmDerivedPullbackSectionIso hX hProd action.one_smul E₁).hom).1
  simp only [← Category.assoc]
  rw [← h2]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]

/-- The transported projection-to-action isomorphism for a retract: if `e` is split by
`(i, r)` and is equivariant for `δ`, then `p^*i ≫ δ ≫ a^*r` is an isomorphism with inverse
`a^*i ≫ δ⁻¹ ≫ p^*r`. -/
theorem exists_retractDescentIso
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDX : HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    {K M : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (δ : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).obj K ≅
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).obj K)
    (e : K ⟶ K)
    (he : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).map e ≫ δ.hom =
      δ.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).map e)
    (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M) (hri : r ≫ i = e) :
    ∃ α : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).obj M ≅
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd hDX hDerivedProd).obj M,
      α.hom = (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map i ≫ δ.hom ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd hDX hDerivedProd).map r ∧
      α.inv = (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd hDX hDerivedProd).map i ≫ δ.inv ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map r := by
  have heinv : δ.inv ≫
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
        hDerivedProd).map e =
    (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
      action.smul hX hProd hDX hDerivedProd).map e ≫ δ.inv := by
    apply (cancel_epi δ.hom).1
    rw [← Category.assoc, δ.hom_inv_id, Category.id_comp, ← Category.assoc,
      ← he, Category.assoc, δ.hom_inv_id, Category.comp_id]
  have hie : i ≫ e = i := by
    rw [← hri, ← Category.assoc, hir, Category.id_comp]
  refine ⟨⟨(@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map i ≫ δ.hom ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd hDX hDerivedProd).map r,
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd hDX hDerivedProd).map i ≫ δ.inv ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
          hDerivedProd).map r, by
        simp only [Category.assoc]
        rw [reassoc_of% (show (@dmStackDerivedPullback X
              (groupSchemeActionProduct G ⟨X, toBase⟩).X action.smul hX hProd hDX
              hDerivedProd).map r ≫
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              action.smul hX hProd hDX hDerivedProd).map i =
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd hDX hDerivedProd).map e by
            rw [← Functor.map_comp, hri]),
          reassoc_of% he.symm,
          reassoc_of% (show (@dmStackDerivedPullback X
              (groupSchemeActionProduct G ⟨X, toBase⟩).X
              (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
              hDerivedProd).map i ≫
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
              hDerivedProd).map e =
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
              hDerivedProd).map i by
            rw [← Functor.map_comp, hie]),
          reassoc_of% δ.hom_inv_id,
          ← Functor.map_comp, hir,
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
            hDerivedProd).map_id], by
        simp only [Category.assoc]
        rw [reassoc_of% (show (@dmStackDerivedPullback X
              (groupSchemeActionProduct G ⟨X, toBase⟩).X
              (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
              hDerivedProd).map r ≫
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
              hDerivedProd).map i =
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX
            hDerivedProd).map e by
            rw [← Functor.map_comp, hri]),
          reassoc_of% heinv,
          reassoc_of% (show (@dmStackDerivedPullback X
              (groupSchemeActionProduct G ⟨X, toBase⟩).X action.smul hX hProd hDX
              hDerivedProd).map i ≫
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              action.smul hX hProd hDX hDerivedProd).map e =
            (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
              action.smul hX hProd hDX hDerivedProd).map i by
            rw [← Functor.map_comp, hie]),
          reassoc_of% δ.inv_hom_id,
          ← Functor.map_comp, hir,
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd hDX hDerivedProd).map_id]⟩, rfl, rfl⟩

/-- Descent for a retract: if `K` has action-groupoid descent and `e : K ⟶ K` is an
equivariant idempotent split by `(i, r)` with `r ≫ i = e`, then the retract `M` carries the
descent `p^*i ≫ δ ≫ a^*r`, and the inclusion `i` is equivariant for it. -/
theorem equivariantDescentOfEquivariantRetract
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)]
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (G := G) toBase))}
    {K M : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple)
    (e : K ⟶ K) (he : IsEquivariantDerivedHom hX action desc desc e)
    (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M) (hri : r ≫ i = e) :
    ∃ descM : EquivariantActionGroupoidDescent S G hX action M hProd hDerivedProd
      hTriple hDerivedTriple,
      IsEquivariantDerivedHom hX action descM desc i := by
  have he' : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
        hDerivedProd).map e ≫ desc.descentIso.hom =
      desc.descentIso.hom ≫ (@dmStackDerivedPullback X
        (groupSchemeActionProduct G ⟨X, toBase⟩).X action.smul hX hProd (smallEtaleHasDerivedCategory X)
        hDerivedProd).map e := he
  obtain ⟨αM, hαMhom, -⟩ := exists_retractDescentIso hX action desc.descentIso e he' i r hir hri
  have hiEquiv : (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
        hDerivedProd).map i ≫ desc.descentIso.hom =
      αM.hom ≫ (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
        action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map i := by
    have hie : i ≫ e = i := by
      rw [← hri, ← Category.assoc, hir, Category.id_comp]
    rw [hαMhom]
    simp only [Category.assoc]
    rw [(show (@dmStackDerivedPullback X
          (groupSchemeActionProduct G ⟨X, toBase⟩).X action.smul hX hProd (smallEtaleHasDerivedCategory X)
          hDerivedProd).map r ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map i =
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map e by
        rw [← Functor.map_comp, hri]),
      he'.symm,
      reassoc_of% (show (@dmStackDerivedPullback X
          (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
          hDerivedProd).map i ≫
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
          hDerivedProd).map e =
        (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd (smallEtaleHasDerivedCategory X)
          hDerivedProd).map i by
        rw [← Functor.map_comp, hie])]
  have hCocM : (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
        (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
        hDerivedTriple).mapIso αM =
      actionGroupoidCocycleIso S G hX action M hProd hDerivedProd hTriple hDerivedTriple
        desc.faceDropAction αM := by
    rw [actionGroupoidCocycleIso_eq]
    apply Iso.ext
    have hdesc : (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
          hDerivedTriple).map desc.descentIso.hom =
      (dmDerivedCocycleIso hX hProd hTriple (smallEtaleHasDerivedCategory X) hDerivedProd hDerivedTriple
        (action.mulWhisker_snd.trans action.faceDrop_snd.symm) desc.faceDropAction
        action.mul_smul.symm K desc.descentIso).hom := by
      have h := congrArg Iso.hom desc.descentCocycle
      rw [actionGroupoidCocycleIso_eq] at h
      exact h
    have h1 := dmDerivedCocycleIso_naturality (hTriple := hTriple) (hDerivedTriple := hDerivedTriple) hX action desc.faceDropAction αM
      desc.descentIso i hiEquiv
    simp only [Functor.mapIso_hom, hαMhom, Functor.map_comp, Category.assoc] at h1 ⊢
    rw [hdesc, reassoc_of% h1,
      (show (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
            (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
            hDerivedTriple).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map i) ≫
          (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
            (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
            hDerivedTriple).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map r) = 𝟙 _ by
        rw [← Functor.map_comp, ← Functor.map_comp, hir,
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map_id,
          (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X
            (tripDom (G := G) toBase) action.mulWhisker hProd hTriple hDerivedProd
            hDerivedTriple).map_id]),
      Category.comp_id]
  have hUnitM : (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
        action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).mapIso αM =
      actionGroupoidUnitIso S G hX action M hProd hDerivedProd := by
    rw [actionGroupoidUnitIso_eq]
    apply Iso.ext
    have hdesc : (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
          action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map desc.descentIso.hom =
      (dmDerivedUnitIso hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd
        action.unitMap_snd action.one_smul K).hom := by
      have h := congrArg Iso.hom desc.descentUnit
      rw [actionGroupoidUnitIso_eq] at h
      exact h
    have h1 := dmDerivedUnitIso_naturality (hProd := hProd) hX action i
    simp only [Functor.mapIso_hom, hαMhom, Functor.map_comp, Category.assoc] at h1 ⊢
    rw [hdesc, reassoc_of% h1,
      (show (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
            action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map i) ≫
          (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
            action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map
          ((@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map r) = 𝟙 _ by
        rw [← Functor.map_comp, ← Functor.map_comp, hir,
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd (smallEtaleHasDerivedCategory X) hDerivedProd).map_id,
          (@dmStackDerivedPullback (groupSchemeActionProduct G ⟨X, toBase⟩).X X
            action.unitMap hProd hX hDerivedProd (smallEtaleHasDerivedCategory X)).map_id]),
      Category.comp_id]
  have hQc : IsDmSmallQcoh hX M := isDmSmallQcoh_of_retract hX desc.quasicoherent i r hir
  let descM : EquivariantActionGroupoidDescent S G hX action M hProd hDerivedProd
      hTriple hDerivedTriple :=
    { quasicoherent := hQc
      descentIso := αM
      faceDropAction := desc.faceDropAction
      descentCocycle := hCocM
      descentUnit := hUnitM }
  exact ⟨descM, hiEquiv⟩

end HodgeAtoms
