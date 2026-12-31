module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_connectable
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_neutral_galois
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_on_substack_field_test_rel_connectable
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Lemma39
import Mathlib.FieldTheory.Galois.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- On a single field-valued generic test, a compatible section value comes from the coarse
function field. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_test_value"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTestValue
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (s : functionField X.X ξ)
      (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
      (hT : IsReduced T)
      (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
      (g : T ⟶ Spec V.functionField),
      IsSpecOfField T →
      c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
      ∃ f : substackFunctionField X W,
        s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  classical
  dsimp only
  obtain ⟨N, hNfield, hNalg, hNfin, hNGal, y₀, hT₀, hx₀, g₀, hcoarse₀, hgAlg⟩ :=
    coarseGenericSectionDescendsOnSubstack_fieldTestNeutralGalois X W ξ hξ
  letI := hNfield
  letI := hNalg
  letI := hNfin
  letI := hNGal
  intro s T x hT hx g hField hGeneric
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  haveI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  have hNspec : IsSpecOfField (Spec (CommRingCat.of N)) :=
    ⟨CommRingCat.of N, Field.toIsField _, ⟨Iso.refl _⟩⟩
  -- The `appTop` of a map between spectra of fields is injective.
  have hSpecInj : ∀ (K M' : Type u) [Field K] [Field M']
      (f : Spec (CommRingCat.of M') ⟶ Spec (CommRingCat.of K)),
      Function.Injective f.appTop := by
    intro K M' _ _ f
    let ψ : K →+* M' :=
      (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) ≫
        (Scheme.ΓSpecIso (CommRingCat.of M')).hom).hom
    have hψ : Function.Injective ψ := by
      have hker : RingHom.ker ψ = ⊥ := by
        rcases IsSimpleOrder.eq_bot_or_eq_top (RingHom.ker ψ) with h | h
        · exact h
        · exfalso
          have hmem1 : (1 : K) ∈ RingHom.ker ψ := by rw [h]; exact Submodule.mem_top
          have h10 : ψ 1 = 0 := RingHom.mem_ker.mp hmem1
          have h11 : ψ 1 = 1 := map_one ψ
          rw [h10] at h11
          exact zero_ne_one h11
      exact (RingHom.injective_iff_ker_eq_bot ψ).mpr hker
    intro w₁ w₂ h12
    have ha : ψ ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₁) =
        (Scheme.ΓSpecIso (CommRingCat.of M')).hom (f.appTop w₁) := by simp [ψ]
    have hb : ψ ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₂) =
        (Scheme.ΓSpecIso (CommRingCat.of M')).hom (f.appTop w₂) := by simp [ψ]
    rw [h12] at ha
    have hc : ψ ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₁) =
        ψ ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₂) := by rw [ha, hb]
    have hd := hψ hc
    have he : (Scheme.ΓSpecIso (CommRingCat.of K)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₁) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv
          ((Scheme.ΓSpecIso (CommRingCat.of K)).hom w₂) := congrArg _ hd
    rw [CommRingCat.inv_hom_apply, CommRingCat.inv_hom_apply] at he
    exact he
  let a₀ : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
    ⟨⟨Spec (CommRingCat.of N), (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀⟩,
      hT₀, hx₀⟩
  let β := s.1 a₀
  let b : N := (Scheme.ΓSpecIso (CommRingCat.of N)).hom β
  have pullCompX : ∀ {A B C : Scheme.{u}} (u : A ⟶ B) (v : B ⟶ C)
      (o : X.X.toSchPseudofunctor.obj ⟨op C⟩),
      (X.X.toSchPseudofunctor.map (u ≫ v).op.toLoc).toFunctor.obj o ≅
        (X.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((X.X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj o) := by
    intro A B C u v o
    let e := X.X.toSchPseudofunctor.mapComp v.op.toLoc u.op.toLoc
    refine {
      hom := e.hom.toNatTrans.app o
      inv := e.inv.toNatTrans.app o
      hom_inv_id := by simp
      inv_hom_id := by simp
    }
  -- The value at `y₀`, read in `N`, is fixed by the Galois group.
  have hFixed : ∀ (σ : AlgEquiv ↥V.functionField N N), σ b = b := by
    intro σ
    let shat : CommRingCat.of N ⟶ CommRingCat.of N :=
      CommRingCat.ofHom σ.toRingEquiv.toRingHom
    let yσ := (W.W.toStack.toSchPseudofunctor.map
      (Spec.map shat).op.toLoc).toFunctor.obj y₀
    have hcoarseσ : c.2.2.2.1.app (op (Spec (CommRingCat.of N)))
        (((Spec.map shat) ≫ g₀) ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ) := by
      calc c.2.2.2.1.app (op (Spec (CommRingCat.of N)))
            (((Spec.map shat) ≫ g₀) ≫ V.fromSpecStalk (genericPoint V))
          = c.2.2.2.1.app (op (Spec (CommRingCat.of N)))
            ((yoneda.obj V).map (Spec.map shat).op
              (g₀ ≫ V.fromSpecStalk (genericPoint V))) := by simp [Category.assoc]
        _ = c.1.left.obj.map (Spec.map shat).op
            (c.2.2.2.1.app (op (Spec (CommRingCat.of N)))
              (g₀ ≫ V.fromSpecStalk (genericPoint V))) := by
            exact congrArg (fun k => k (g₀ ≫ V.fromSpecStalk (genericPoint V)))
              (c.2.2.2.1.naturality (Spec.map shat).op)
        _ = c.1.left.obj.map (Spec.map shat).op
            (pt c.1.left.obj
              ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀)) := by
            rw [hcoarse₀]
        _ = pt c.1.left.obj
            ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ) :=
            (hom_eq c.1.left.obj
              ((Cat.Hom.toNatIso
                (c.2.1.left.naturality (Spec.map shat).op.toLoc)).hom.app y₀)).symm
    have hTσ : IsReduced (Spec (CommRingCat.of N)) := inferInstance
    have hxσ : ∀ t : Spec (CommRingCat.of N),
        StackPoints.ofObj ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ) t
          = ξ := by
      intro t
      have hvia : StackPoints.ofObj
          ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ) t =
          StackPoints.ofObj ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀)
            ((Spec.map shat) t) := by
        simp only [StackPoints.ofObj]
        apply Quot.sound
        refine ⟨Spec ((Spec (CommRingCat.of N)).residueField t),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          𝟙 _, Spec.map ((Spec.map shat).residueFieldMap t), ?_⟩
        have hj : Spec.map ((Spec.map shat).residueFieldMap t) ≫
            (Spec (CommRingCat.of N)).fromSpecResidueField ((Spec.map shat) t) =
            (Spec (CommRingCat.of N)).fromSpecResidueField t ≫ (Spec.map shat) :=
          (Spec.map shat).SpecMap_residueFieldMap_fromSpecResidueField t
        exact ⟨(Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
            (.mk (op (Spec ((Spec (CommRingCat.of N)).residueField t)))))).app _ ≪≫
          (X.X.toSchPseudofunctor.map ((Spec (CommRingCat.of N)).fromSpecResidueField t).op.toLoc
             ).toFunctor.mapIso
            (X :=
              (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ)
            (Y :=
              (X.X.toSchPseudofunctor.map (Spec.map shat).op.toLoc).toFunctor.obj
                ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀))
            ((Cat.Hom.toNatIso (i.naturality (Spec.map shat).op.toLoc)).app y₀) ≪≫
          (pullCompX ((Spec (CommRingCat.of N)).fromSpecResidueField t) (Spec.map shat)
            ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀)).symm ≪≫
          eqToIso (by rw [← hj]) ≪≫
          (pullCompX (Spec.map ((Spec.map shat).residueFieldMap t))
            ((Spec (CommRingCat.of N)).fromSpecResidueField ((Spec.map shat) t))
            ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀))⟩
      rw [hvia]
      exact hx₀ _
    have hMapsEq : g₀ = (Spec.map shat) ≫ g₀ := by
      have hAppTop : ((Spec.map shat) ≫ g₀).appTop = g₀.appTop := by
        ext z
        let f₀ := (Scheme.ΓSpecIso (CommRingCat.of V.functionField)).hom z
        have hz : (Scheme.ΓSpecIso (CommRingCat.of V.functionField)).inv f₀ = z := by
          simp [f₀]
        rw [← hz, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.comp_apply]
        calc
          (Spec.map shat).appTop
              (g₀.appTop ((Scheme.ΓSpecIso (CommRingCat.of V.functionField)).inv f₀)) =
            (Spec.map shat).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of N)).inv (algebraMap V.functionField N f₀)) := by
                exact congrArg (Spec.map shat).appTop (hgAlg f₀)
          _ = (Scheme.ΓSpecIso (CommRingCat.of N)).inv (algebraMap V.functionField N f₀) := by
            rw [Hironaka.Resolution.appTop_Spec_map_ΓSpecIso_inv]
            simpa [shat] using
              congrArg (Scheme.ΓSpecIso (CommRingCat.of N)).inv (σ.commutes f₀)
          _ = g₀.appTop ((Scheme.ΓSpecIso (CommRingCat.of V.functionField)).inv f₀) :=
            (hgAlg f₀).symm
      calc
        g₀ = (Spec (CommRingCat.of N)).toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso (CommRingCat.of V.functionField)).inv ≫ g₀.appTop) :=
          (Hironaka.Resolution.toSpecΓ_comp_Spec_map_appTop g₀).symm
        _ = (Spec (CommRingCat.of N)).toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso (CommRingCat.of V.functionField)).inv ≫
              ((Spec.map shat) ≫ g₀).appTop) := by rw [← hAppTop]
        _ = (Spec.map shat) ≫ g₀ :=
          Hironaka.Resolution.toSpecΓ_comp_Spec_map_appTop ((Spec.map shat) ≫ g₀)
    obtain ⟨M, hMf, h, hIso, hxL1, hxL2⟩ :=
      coarseGenericSectionDescendsOnSubstack_fieldTestRelConnectable X W ξ hξ
        (Spec (CommRingCat.of N)) y₀ hx₀ g₀ hNspec hcoarse₀ yσ ((Spec.map shat) ≫ g₀) hxσ hcoarseσ hMapsEq
    letI := hMf
    -- the pulled-back tests
    let a₁ : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
      ⟨⟨Spec (CommRingCat.of M),
        (i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj y₀)⟩,
        inferInstance, hxL1⟩
    let a₂ : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
      ⟨⟨Spec (CommRingCat.of M),
        (i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj yσ)⟩,
        inferInstance, hxL2⟩
    have hNat : ∀ (z : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (CommRingCat.of N))))),
        Nonempty (((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj z)) ≅
          (X.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj z)) := fun z =>
      ⟨(Cat.Hom.toNatIso (i.naturality h.op.toLoc)).app z⟩
    have hσNat : Nonempty (((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ) ≅
        (X.X.toSchPseudofunctor.map (Spec.map shat).op.toLoc).toFunctor.obj
          ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀)) :=
      ⟨(Cat.Hom.toNatIso (i.naturality (Spec.map shat).op.toLoc)).app y₀⟩
    have hTwist : s.1 ⟨⟨Spec (CommRingCat.of N),
          (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ⟩, hTσ, hxσ⟩ =
        (Spec.map shat).appTop β :=
      s.2 a₀ ⟨⟨Spec (CommRingCat.of N),
        (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ⟩, hTσ, hxσ⟩
          (Spec.map shat) hσNat
    obtain ⟨e⟩ := hIso
    have hIdIso : Nonempty (((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj y₀)) ≅
          (X.X.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of M))).op.toLoc).toFunctor.obj
            ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj yσ))) :=
      ⟨((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.mapIso e).trans
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (CommRingCat.of M)))))).app
            ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj yσ))).symm⟩
    have hPull1 : s.1 a₁ = h.appTop β := s.2 a₀ a₁ h (hNat y₀)
    have hPull2 : s.1 a₂ = h.appTop (s.1 ⟨⟨Spec (CommRingCat.of N),
          (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ⟩, hTσ, hxσ⟩) :=
      s.2 ⟨⟨Spec (CommRingCat.of N),
        (i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj yσ⟩, hTσ, hxσ⟩ a₂ h (hNat yσ)
    have hSame : s.1 a₁ = s.1 a₂ := by
      have h := s.2 a₂ a₁ (𝟙 (Spec (CommRingCat.of M))) hIdIso
      rw [Scheme.Hom.id_appTop] at h
      exact h
    rw [hPull1, hPull2, hTwist] at hSame
    have hEqN : β = (Spec.map shat).appTop β :=
      (hSpecInj N M h) hSame
    have htrans : (Scheme.ΓSpecIso (CommRingCat.of N)).hom
        ((Spec.map shat).appTop β) = σ b := by
      have hΓ : ∀ {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
          (e : Spec (.of R) ⟶ Spec (CommRingCat.of N)),
          g ((Scheme.ΓSpecIso (.of R)).hom (e.appTop β)) =
            (Scheme.ΓSpecIso (.of S)).hom ((Spec.map (CommRingCat.ofHom g) ≫ e).appTop β) := by
        intro R S _ _ g e
        have hnat := congrArg (fun m => m (e.appTop β))
          (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)))
        rw [Scheme.Hom.comp_appTop]
        exact hnat.symm
      have h := hΓ (g := σ.toRingEquiv.toRingHom) (e := 𝟙 (Spec (CommRingCat.of N)))
      simpa [shat] using h.symm
    exact calc σ b = (Scheme.ΓSpecIso (CommRingCat.of N)).hom ((Spec.map shat).appTop β) :=
        htrans.symm
      _ = (Scheme.ΓSpecIso (CommRingCat.of N)).hom β := by rw [← hEqN]
      _ = b := rfl
  -- The fixed field is the base field.
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : V.functionField,
      algebraMap V.functionField N f₀ = b := by
    have hmem : b ∈ IntermediateField.fixedField
        (⊤ : Subgroup (AlgEquiv ↥V.functionField N N)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro f _
      exact hFixed f
    have htop : IntermediateField.fixedField
        (⊤ : Subgroup (AlgEquiv ↥V.functionField N N)) =
        (⊥ : IntermediateField V.functionField N) := by
      rw [← IntermediateField.fixingSubgroup_bot]
      exact IsGalois.fixedField_fixingSubgroup _
    rw [htop, IntermediateField.mem_bot] at hmem
    obtain ⟨f₀, hf₀⟩ := hmem
    exact ⟨f₀, hf₀⟩
  refine ⟨f₀, ?_⟩
  let fieldIso : Spec (substackFunctionField X W) ≅ Spec V.functionField :=
    eqToIso (congrArg Spec (substackFunctionField_def X W))
  obtain ⟨M, hMf, h₁, h₂, hEqField, hIso, hxL₁, hxL₂⟩ :=
    coarseGenericSectionDescendsOnSubstack_fieldTestConnectable X W ξ hξ
      T x hT hx (g ≫ fieldIso.inv) hField
      (by simpa only [fieldIso, Category.assoc, Iso.inv_hom_id_assoc] using hGeneric)
      (Spec (CommRingCat.of N)) y₀ hT₀ hx₀ (g₀ ≫ fieldIso.inv) hNspec
      (by simpa only [fieldIso, Category.assoc, Iso.inv_hom_id_assoc] using hcoarse₀)
  have hEq : h₁ ≫ g = h₂ ≫ g₀ := by
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ fieldIso.hom) hEqField
  letI := hMf
  -- the pulled-back tests
  let a₃ : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
    ⟨⟨Spec (CommRingCat.of M),
      (i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj x)⟩,
      inferInstance, hxL₁⟩
  let a₄ : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
    ⟨⟨Spec (CommRingCat.of M),
      (i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj y₀)⟩,
      inferInstance, hxL₂⟩
  have hNatT : Nonempty (((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj x)) ≅
        (X.X.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj
          ((i.app (.mk (op T))).toFunctor.obj x)) :=
    ⟨(Cat.Hom.toNatIso (i.naturality h₁.op.toLoc)).app x⟩
  have hNatN : Nonempty (((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj y₀)) ≅
        (X.X.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj
          ((i.app (.mk (op (Spec (CommRingCat.of N))))).toFunctor.obj y₀)) :=
    ⟨(Cat.Hom.toNatIso (i.naturality h₂.op.toLoc)).app y₀⟩
  let aT : ({a : (U : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op U)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) :=
    ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩
  obtain ⟨e⟩ := hIso
  have hIdIso2 : Nonempty (((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map h₁.op.toLoc).toFunctor.obj x)) ≅
        (X.X.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of M))).op.toLoc).toFunctor.obj
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj y₀))) :=
    ⟨((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.mapIso e).trans
      ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (CommRingCat.of M)))))).app
          ((i.app (.mk (op (Spec (CommRingCat.of M))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map h₂.op.toLoc).toFunctor.obj y₀))).symm⟩
  have hPullT : s.1 a₃ = h₁.appTop (s.1 aT) := s.2 aT a₃ h₁ hNatT
  have hPullN : s.1 a₄ = h₂.appTop β := s.2 a₀ a₄ h₂ hNatN
  have hSame2 : s.1 a₃ = s.1 a₄ := by
    have h := s.2 a₄ a₃ (𝟙 (Spec (CommRingCat.of M))) hIdIso2
    rw [Scheme.Hom.id_appTop] at h
    exact h
  have hβg : β = g₀.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀) := by
    have hhom : (Scheme.ΓSpecIso (CommRingCat.of N)).hom β =
        algebraMap V.functionField N f₀ := hf₀.symm
    have hhom2 : (Scheme.ΓSpecIso (CommRingCat.of N)).hom
        (g₀.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀)) =
        algebraMap V.functionField N f₀ := by
      rw [hgAlg f₀]
      exact CommRingCat.hom_inv_apply _ _
    have hHomEq := hhom.trans hhom2.symm
    have hInvEq := congrArg (Scheme.ΓSpecIso (CommRingCat.of N)).inv hHomEq
    rw [CommRingCat.inv_hom_apply, CommRingCat.inv_hom_apply] at hInvEq
    exact hInvEq
  rw [hPullT, hPullN, hβg] at hSame2
  have hinj : Function.Injective h₁.appTop := by
    intro a b hab
    obtain ⟨K, hK, ⟨e⟩⟩ := hField
    let _ := hK.toField
    have hcomp : Function.Injective ((h₁ ≫ e.hom).appTop) :=
      hSpecInj (↑K) M _
    have hcan : ∀ z : Γ(T, ⊤), e.hom.appTop (e.inv.appTop z) = z := by
      intro z
      have hA : ((e.hom ≫ e.inv).appTop) z = z := by
        rw [CategoryTheory.Iso.hom_inv_id e]
        rfl
      rw [show ((e.hom ≫ e.inv).appTop) z = e.hom.appTop (e.inv.appTop z) from rfl] at hA
      exact hA
    have keyEq : ((h₁ ≫ e.hom).appTop) (e.inv.appTop a) =
        ((h₁ ≫ e.hom).appTop) (e.inv.appTop b) := by
      have h1 : ((h₁ ≫ e.hom).appTop) (e.inv.appTop a) = h₁.appTop a := by
        have hcomp' : (h₁ ≫ e.hom).appTop = e.hom.appTop ≫ h₁.appTop :=
          Scheme.Hom.comp_appTop h₁ e.hom
        rw [hcomp']
        have : (e.hom.appTop ≫ h₁.appTop) (e.inv.appTop a) =
            h₁.appTop (e.hom.appTop (e.inv.appTop a)) := rfl
        rw [this, hcan a]
      have h2 : ((h₁ ≫ e.hom).appTop) (e.inv.appTop b) = h₁.appTop b := by
        have hcomp' : (h₁ ≫ e.hom).appTop = e.hom.appTop ≫ h₁.appTop :=
          Scheme.Hom.comp_appTop h₁ e.hom
        rw [hcomp']
        have : (e.hom.appTop ≫ h₁.appTop) (e.inv.appTop b) =
            h₁.appTop (e.hom.appTop (e.inv.appTop b)) := rfl
        rw [this, hcan b]
      rw [h1, h2, hab]
    have h0 : e.inv.appTop a = e.inv.appTop b := hcomp keyEq
    have hmap : e.hom.appTop (e.inv.appTop a) = e.hom.appTop (e.inv.appTop b) :=
      congrArg _ h0
    rw [hcan, hcan] at hmap
    exact hmap
  have hfinal : s.1 aT = g.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀) := by
    have hchain : h₁.appTop (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀)) =
        h₂.appTop (g₀.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀)) := by
      calc h₁.appTop (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀))
          = ((h₁ ≫ g).appTop) ((Scheme.ΓSpecIso V.functionField).inv f₀) := rfl
        _ = ((h₂ ≫ g₀).appTop) ((Scheme.ΓSpecIso V.functionField).inv f₀) := by rw [hEq]
        _ = h₂.appTop (g₀.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀)) := rfl
    have hkey : h₁.appTop (s.1 aT) =
        h₁.appTop (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f₀)) := hSame2.trans hchain.symm
    exact hinj hkey
  exact hfinal

end HodgeAtoms.Stack
