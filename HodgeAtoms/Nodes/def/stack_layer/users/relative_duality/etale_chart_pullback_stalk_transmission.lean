module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import TauCeti.RingTheory.StrictHenselization.Map

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.is_etale_chart_germ_at

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_phi_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.strictHenselization_adjust_source_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transmission of the one-chart stalk identification across a morphism of stacks: given the
one-chart data for the chart `b` of `X'` (the germ map `ιV`, the strict henselization
isomorphism `i₂` and the point map `lamV`), the compatible chart square `ηsq` and compatible
lifts, there is corresponding one-chart data `ιU`, `i₁`, `lamU` for the chart `a` of `X`, at the
pullback stalk, such that the stalk of the structure morphism intertwines the germ maps along
the chart stalk map of `f` and intertwines the point maps along `φr`. -/
@[blueprint "etale_chart_pullback_stalk_transmission"]
theorem etaleChartPullbackStalkTransmission {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X')
    (hb : IsRepresentableWith (HoldsViaSome @Etale) b)
    (f : V ⟶ U)
    (φs : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
      (φs.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
        ULift.up (Discrete.mk (w ≫ f)))
    (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) (φs ≫ a))
    (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
    (htf : t ≫ f = s)
    (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk t)) ≅
        (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
    (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk s)) ≅
        (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
    (hcompatSq :
      ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
        ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
          (ULift.up (Discrete.mk t))) ≫
          (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
            (eqToHom ((hφs (Spec (CommRingCat.of x.K)) t).trans
              (congrArg (fun w => ULift.up (Discrete.mk w)) htf))))
    (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V) (hy : t ξ = y)
    (ιV : ↥(V.presheaf.stalk y) →+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X'.toSchPseudofunctor)))
    (i₂ : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X'.toSchPseudofunctor)) ≃+*
        ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
          (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))))
    (lamV : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X'.toSchPseudofunctor)) →+*
        SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))
    (hgermV : IsEtaleChartGermAt p x e V b t ηT ξ y ιV)
    (hιi₂ : i₂.toRingHom.comp ιV =
        algebraMap ↥(V.presheaf.stalk y)
          ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))))
    (hlamV : lamV.comp ιV = algebraMap ↥(V.presheaf.stalk y)
        (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))
    (hptV : (TauCeti.StrictHenselization.toTarget ↥(V.presheaf.stalk y)
        (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).toRingHom.comp
          i₂.toRingHom = lamV)
    (φr : SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))) →+*
        SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))
    (hφr : φr.comp (algebraMap ↥(U.presheaf.stalk (f y))
        (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) =
      (algebraMap ↥(V.presheaf.stalk y)
        (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).comp
        (f.stalkMap y).hom) :
    ∃ (ιU : ↥(U.presheaf.stalk (f y)) →+*
        ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage
            (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))))
      (i₁ : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage
            (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))) ≃+*
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))))
      (lamU : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage
            (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))) →+*
        SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y)))),
      i₁.toRingHom.comp ιU =
          algebraMap ↥(U.presheaf.stalk (f y))
            ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
              (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) ∧
      lamU.comp ιU =
          algebraMap ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y)))) ∧
      (TauCeti.StrictHenselization.toTarget ↥(U.presheaf.stalk (f y))
        (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))).toRingHom.comp
          i₁.toRingHom = lamU ∧
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp ιU =
        ιV.comp (f.stalkMap y).hom ∧
      lamV.comp (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) =
        φr.comp lamU := by
  have hφeq : φs = ofPresheafHom (yoneda.map f) := etaleChartPullback_phi_eq f φs hφs
  have ηf : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (yoneda.map f)) a)
      (Pseudofunctor.StrongTrans.vcomp b g) := by
    rw [← hφeq]
    exact ηsq.symm
  obtain ⟨q, eq, E, hq, hEqVal, hθE⟩ :=
    transportedPoint_sheafFiber_of_charts g hX hX' p x e a ha b hb f ηf s t htf ηT
  let gx : GeometricPoint X :=
    { K := x.K, point := Pseudofunctor.StrongTrans.vcomp x.point g }
  have hgx : gx.point = x.point.vcomp g := rfl
  obtain ⟨ξ₁, y₁, hy₁, ιraw, iraw, lamraw, hgermU, hiraw, hlamraw, hptraw⟩ :=
    stackEtaleStalkIso_of_chart hX q gx eq U a ha s ηS
  have hξ : ξ = ξ₁ := Subsingleton.elim ξ ξ₁
  subst hξ
  have hfy : y₁ = f y := by
    rw [← hy₁, ← htf]
    show f (t ξ) = f y
    rw [hy]
  subst hfy
  have hγerm := etaleChartPullback_germ_square g hX hX' p x e U a ha V b hb f φs hφs hφeq
    ηsq s t htf ηT ηS hcompatSq ξ y hy ιV hgermV q eq E hq hEqVal hθE
    ιraw hgermU
  let eE : ↥((q.sheafFiber (A := CommRingCat.{u + 1})).obj
        (structureSheafCommRing X.toSchPseudofunctor)) ≃+*
      ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
        ((Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor))) :=
    { toFun := (E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom
      invFun := (E.inv.app (structureSheafCommRing X.toSchPseudofunctor)).hom
      left_inv := fun z => by
        have h := ConcreteCategory.congr_hom
          (E.app (structureSheafCommRing X.toSchPseudofunctor)).hom_inv_id z
        simpa using h
      right_inv := fun z => by
        have h := ConcreteCategory.congr_hom
          (E.app (structureSheafCommRing X.toSchPseudofunctor)).inv_hom_id z
        simpa using h
      map_mul' := (E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.map_mul
      map_add' := (E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.map_add }
  have hi1raw : (eE.symm.trans iraw).toRingHom.comp
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιraw) =
      algebraMap ↥(U.presheaf.stalk (f y))
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) := by
    ext a
    have h1 : iraw.toRingHom (ιraw a) =
        algebraMap ↥(U.presheaf.stalk (f y))
          ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) a := by
      have h := DFunLike.congr_fun hiraw a
      simpa using h
    have h2 : eE.symm
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom (ιraw a)) =
        ιraw a := eE.left_inv _
    simp only [RingHom.comp_apply]
    show iraw (eE.symm
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom (ιraw a))) = _
    rw [h2]
    exact h1
  have hιUalg : ∀ a : ↥(U.presheaf.stalk (f y)),
      (eE.symm.trans iraw).symm.toRingHom
        (algebraMap ↥(U.presheaf.stalk (f y))
          ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) a) =
        ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιraw) a := by
    intro a
    have h := DFunLike.congr_fun hi1raw a
    simp only [RingHom.comp_apply] at h
    rw [← h]
    simp
  have hΨbase : (i₂.toRingHom.comp
        ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp
        (eE.symm.trans iraw).symm.toRingHom)).comp
        (algebraMap ↥(U.presheaf.stalk (f y))
          ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y)))))) =
      (algebraMap ↥(V.presheaf.stalk y)
        ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
          (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))).comp
        (f.stalkMap y).hom := by
    ext a
    simp only [RingHom.comp_apply]
    rw [hιUalg a]
    have hg1 : (((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
        (((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιraw) a) =
        ιV ((f.stalkMap y).hom a) := by
      have h := DFunLike.congr_fun hγerm a
      simpa using h
    rw [hg1]
    have hg2 : i₂.toRingHom (ιV ((f.stalkMap y).hom a)) =
        algebraMap ↥(V.presheaf.stalk y)
          ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))
          ((f.stalkMap y).hom a) := by
      have h := DFunLike.congr_fun hιi₂ ((f.stalkMap y).hom a)
      simpa using h
    exact hg2
  have hlocAlg : ∀ (R : Type u) [CommRing R] [IsLocalRing R],
      IsLocalHom (algebraMap R (SeparableClosure (IsLocalRing.ResidueField R))) := by
    intro R _ _
    refine ⟨fun a ha => ?_⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro hzero
    exact ha.ne_zero (by
      rw [IsScalarTower.algebraMap_apply R (IsLocalRing.ResidueField R)
        (SeparableClosure (IsLocalRing.ResidueField R)) a,
        IsLocalRing.ResidueField.algebraMap_eq, hzero]
      simp)
  haveI := hlocAlg ↥(U.presheaf.stalk (f y))
  haveI := hlocAlg ↥(V.presheaf.stalk y)
  have hΨloc : IsLocalHom (i₂.toRingHom.comp
      ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp
      (eE.symm.trans iraw).symm.toRingHom)) := by
    have hmaxA := TauCeti.StrictHenselization.maximalIdeal_eq_map
      ↥(U.presheaf.stalk (f y))
      (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))
    have hmaxB := TauCeti.StrictHenselization.maximalIdeal_eq_map
      ↥(V.presheaf.stalk y)
      (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))
    have hle : ((IsLocalRing.maximalIdeal ↥(U.presheaf.stalk (f y))).map
          (algebraMap ↥(U.presheaf.stalk (f y))
            ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
              (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))))).map
          (i₂.toRingHom.comp
            ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
              (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom).comp
            (eE.symm.trans iraw).symm.toRingHom)) ≤
        (IsLocalRing.maximalIdeal ↥(V.presheaf.stalk y)).map
          (algebraMap ↥(V.presheaf.stalk y)
            ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
              (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))) := by
      rw [Ideal.map_map, hΨbase, ← Ideal.map_map]
      exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le (f.stalkMap y).hom)
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have haA : a ∈ IsLocalRing.maximalIdeal
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hna
    rw [hmaxA] at haA
    have hmem := hle (Ideal.mem_map_of_mem _ haA)
    rw [← hmaxB] at hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem ha
  obtain ⟨i₁', lamU, hi₁', hlamU, hptU, -, hlamθ, -⟩ :=
    strictHenselization_adjust_source_iso (f.stalkMap y).hom φr hφr
      ((E.hom.app (structureSheafCommRing X.toSchPseudofunctor)).hom.comp ιraw) ιV
      (eE.symm.trans iraw) i₂
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) lamV
      hi1raw hιi₂ hptV hγerm hΨloc
  exact ⟨_, i₁', lamU, hi₁', hlamU, hptU, hγerm, hlamθ⟩

end HodgeAtoms.Stack
