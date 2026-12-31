module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.api
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import all HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Two strong transformations with a common vertical comparison after
a total equivalence are isomorphic. -/
theorem strongTransIso_of_presented_lifts {C : Type*} [Category* C]
    {F P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {D : Type*} [Category* D]
    (cP : P.CoGrothendieck ⥤ D) [cP.IsEquivalence] (π : D ⥤ C)
    (hcP : cP ⋙ π = Pseudofunctor.CoGrothendieck.forget P)
    (k k' : F ⟶ P) (N : F.CoGrothendieck ⥤ D)
    (eK : Pseudofunctor.CoGrothendieck.map k ⋙ cP ≅ N)
    (heK : ∀ x, ∃ h, π.map (eK.hom.app x) = eqToHom h)
    (e' : Pseudofunctor.CoGrothendieck.map k' ⋙ cP ≅ N)
    (he' : ∀ x, ∃ h, π.map (e'.hom.app x) = eqToHom h) :
    Nonempty (k ≅ k') := by
  let mIso : Pseudofunctor.CoGrothendieck.map k ⋙ cP ≅
      Pseudofunctor.CoGrothendieck.map k' ⋙ cP := eK ≪≫ e'.symm
  have hmIso : ∀ x, ∃ h, π.map (mIso.hom.app x) = eqToHom h := by
    intro x
    obtain ⟨a1, ha1⟩ := heK x
    obtain ⟨a2, hvx⟩ := he' x
    have ha2 : π.map (e'.app x).inv = eqToHom a2.symm := by
      rw [← cancel_epi (π.map (e'.app x).hom), ← π.map_comp, Iso.hom_inv_id, π.map_id]
      change 𝟙 _ = π.map (e'.hom.app x) ≫ _
      rw [hvx, eqToHom_trans, eqToHom_refl]
    refine ⟨a1.trans a2.symm, ?_⟩
    change π.map (eK.hom.app x ≫ (e'.app x).inv) = _
    rw [π.map_comp, ha1, ha2, eqToHom_trans]
  let mu : Pseudofunctor.CoGrothendieck.map k ≅ Pseudofunctor.CoGrothendieck.map k' :=
    NatIso.ofComponents (fun x => cP.preimageIso (mIso.app x)) (fun {x y} m => cP.map_injective (by
      rw [cP.map_comp, cP.map_comp]
      exact (congrArg (_ ≫ ·) (cP.map_preimage _)).trans ((mIso.hom.naturality m).trans
        (congrArg (· ≫ _) (cP.map_preimage _).symm))))
  have hmu : ∀ x, (mu.hom.app x).base = 𝟙 x.base := by
    intro x
    have h := Functor.congr_hom hcP (mu.hom.app x)
    have hmap : (cP ⋙ π).map (mu.hom.app x) = π.map (mIso.hom.app x) :=
      congrArg π.map (cP.map_preimage _)
    obtain ⟨a, ha⟩ := hmIso x
    rw [hmap, ha] at h
    apply (cancel_epi (eqToHom (Functor.congr_obj hcP ((Pseudofunctor.CoGrothendieck.map k).obj x)))).1
    apply (cancel_mono (eqToHom (Functor.congr_obj hcP ((Pseudofunctor.CoGrothendieck.map k').obj x)).symm)).1
    refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
    exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
  obtain ⟨i, -⟩ := exists_strongTransIso_of_total k k' mu hmu
  exact ⟨i⟩

/-- Restricting an identity evaluation cocone to the identity section
recovers the marked slice map used in the quotient atlas. -/
theorem marked_unit_evaluation_iso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _)) :
    let PA := stackActionQuotientSlicePresentation G X A
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    Nonempty (jA ≅ (stackActionQuotient_unit_marked_exists G X A).choose) := by
  intro PA k
  let k' := (stackActionQuotient_unit_marked_exists G X A).choose
  obtain ⟨N, mk, hv, hr, e', he'⟩ := (stackActionQuotient_unit_marked_exists G X A).choose_spec.2
  let s := trivialTorsorPointedFamily G
  have vi : ∀ z : X.val.CoGrothendieck, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
      (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (mk z).hom := by
    intro z
    obtain ⟨h, he⟩ := hv z
    have v := Functor.congr_obj (actionSectionFunctor_forget A X.property.1) (op z)
    refine IsHomLift.of_fac' _ _ _ (h.trans v) v ?_
    rw [Category.id_comp, eqToHom_trans]
    exact he
  obtain ⟨eK, heK⟩ := IsTorsorQuotientCoconeEvaluationId.exists_unitLift_iso G
    (X := X) (A := A) qA hA N mk vi (by
      intro z z' f
      rw [Category.assoc, Category.assoc]
      let y := (trivialTorsorFunctor G).obj z'.base
      let : @IsFppfGTorsor S G.X y.base ((torsorTotalSpace G).obj y).X _
          ((torsorTotalSpace G).obj y).mod y.fiber.π := y.fiber.isTorsor
      let initial := torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj y)
        y.fiber.π (s.sec z'.base) (s.sec_π z'.base)
      exact hr f (initial.to
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map
          ((trivialTorsorFunctor G).map f.base))).obj (unitLabel (s.sec z.base)))))
  exact strongTransIso_of_presented_lifts PA.2.val.functor (stackActionQuotientProjection G A)
    PA.2.property k k' N.functor eK heK e' he'

end HodgeAtoms.Stack
