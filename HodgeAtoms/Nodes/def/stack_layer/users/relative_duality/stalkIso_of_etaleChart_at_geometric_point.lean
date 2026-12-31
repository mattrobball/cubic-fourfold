module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import TauCeti.RingTheory.StrictHenselization.Map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_stalk_transmission
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.separableClosure_residueField_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.strictHenselization_map_of_chart_isos

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The stalk of the structure morphism at a geometric point is, via étale charts whose square
commutes as stacks and whose lifts are compatible with that square, identified with the map
induced on strict henselizations of the chart stalks by the chart morphism: the stalk rings are
iso to those strict henselizations and the structure map corresponds to the induced map. -/
@[blueprint "stalkIso_of_etaleChart_at_geometric_point"]
theorem stalkIso_of_etaleChart_at_geometricPoint {X X' : StackInGroupoids.{u}}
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
              (congrArg (fun w => ULift.up (Discrete.mk w)) htf)))) :
    ∃ (ξ : ↥(Spec (CommRingCat.of x.K))) (y : ↥V), t ξ = y ∧
      ∃ (φr : SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))) →+*
          SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))
        (hφr : φr.comp (algebraMap ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) =
          (algebraMap ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).comp
            (f.stalkMap y).hom)
        (i₁ : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage
            (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))) ≃+*
          ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
            (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))))
        (i₂ : ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
          (structureSheafCommRing X'.toSchPseudofunctor)) ≃+*
          ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))),
        (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr).comp i₁.toRingHom =
          i₂.toRingHom.comp
            (((p.sheafFiber (A := CommRingCat.{u + 1})).map
              (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
  obtain ⟨ξ, y, hy, ιV, i₂, lamV, hgermV, hi₂, hlamV, hptV⟩ :=
    stackEtaleStalkIso_of_chart hX' p x e V b hb t ηT
  obtain ⟨φr, hφr⟩ := separableClosureResidueFieldMap_exists (f.stalkMap y).hom
  obtain ⟨ιU, i₁, lamU, hi₁, _hlamU, hptU, hθU, hlamθ⟩ :=
    etaleChartPullbackStalkTransmission g hX hX' p x e U a ha V b hb f φs hφs ηsq s t
      htf ηT ηS hcompatSq ξ y hy ιV i₂ lamV hgermV hi₂ hlamV hptV φr hφr
  refine ⟨ξ, y, hy, φr, hφr, i₁, i₂, ?_⟩
  refine strictHenselization_map_of_chart_isos (f.stalkMap y).hom φr hφr i₁ i₂ _ ?_ ?_
  · ext a
    have hsymm : ∀ z, i₁.symm.toRingHom (i₁.toRingHom z) = z := fun z => by simp
    have ea : algebraMap ↥(U.presheaf.stalk (f y))
        ↥(TauCeti.StrictHenselization.algebra ↥(U.presheaf.stalk (f y))
          (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))) a =
        i₁.toRingHom (ιU a) := by
      have h := DFunLike.congr_fun hi₁ a
      simpa using h.symm
    have eθ : (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) (ιU a) =
        ιV ((f.stalkMap y).hom a) := by
      have h := DFunLike.congr_fun hθU a
      simpa using h
    have ei₂ : i₂.toRingHom (ιV ((f.stalkMap y).hom a)) =
        algebraMap ↥(V.presheaf.stalk y)
          ↥(TauCeti.StrictHenselization.algebra ↥(V.presheaf.stalk y)
            (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y))))
          ((f.stalkMap y).hom a) := by
      have h := DFunLike.congr_fun hi₂ ((f.stalkMap y).hom a)
      simpa using h
    simp only [RingHom.comp_apply]
    rw [ea, hsymm, eθ, ei₂]
  · ext a
    have happly : ∀ z, i₁.toRingHom (i₁.symm.toRingHom z) = z := fun z => by simp
    have eptV : ∀ z, (TauCeti.StrictHenselization.toTarget ↥(V.presheaf.stalk y)
        (SeparableClosure (IsLocalRing.ResidueField ↥(V.presheaf.stalk y)))).toRingHom
        (i₂.toRingHom z) = lamV z := by
      intro z
      have h := DFunLike.congr_fun hptV z
      simpa using h
    have eptU : (TauCeti.StrictHenselization.toTarget ↥(U.presheaf.stalk (f y))
        (SeparableClosure (IsLocalRing.ResidueField ↥(U.presheaf.stalk (f y))))).toRingHom a =
        lamU (i₁.symm.toRingHom a) := by
      have h := DFunLike.congr_fun hptU (i₁.symm.toRingHom a)
      simp only [RingHom.comp_apply, happly] at h
      exact h
    have el : lamV ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom)
        (i₁.symm.toRingHom a)) = φr (lamU (i₁.symm.toRingHom a)) := by
      have h := DFunLike.congr_fun hlamθ (i₁.symm.toRingHom a)
      simpa using h
    simp only [RingHom.comp_apply]
    rw [eptV, el, ← eptU]

end HodgeAtoms.Stack
