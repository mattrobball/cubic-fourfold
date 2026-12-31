module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

/-!
# Étaleness of a descended representation along the quotient atlas
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Characterisation of the fibres of the descended map: two points of `B.space` have the same image under `φ` if and only if they are related by an arrow of the open subgroupoid `P` (with the isomorphism in `X` obtained by transporting the `B` isomorphisms along `η` equal to the isomorphism classified by that arrow through `ι`). -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_phi_related"]
theorem finiteInertia_sliceQuotientMapEtalePropertyPhiRelated (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (hmatch0 : SpaceRepGroupoidMatch R0rep ε GP)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (ha' : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite)) a')
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (GR' : AffineSchemeGroupoid U' R') (hGR's : GR'.source = s') (hGR't : GR'.target = t')
    (hmatch' : SpaceRepGroupoidMatch R'rep ε' GR')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (hunit : GP.unit ≫ ι = GR'.unit)
    (hinv : GP.inverse ≫ ι = ι ≫ GR'.inverse)
    (hcomp : ∀ {T : Scheme.{u}} (p q : T ⟶ P) (h : p ≫ GP.target = q ≫ GP.source),
      pullback.lift (p ≫ ι) (q ≫ ι)
          (by simpa only [Category.assoc, hGR't, hGR's, hGPt, hGPs] using h) ≫
          GR'.composition =
        pullback.lift p q h ≫ GP.composition ≫ ι)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (B : SpaceRep (a0.vcomp f0) t),
      ∀ (R : SpaceRep f0 t) (φ : B.space ⟶ R.space),
        φ ≫ R.toBase = B.toBase →
        (∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
          φ.app b x = R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
            (B.objOf x).snd, (B.objOf x).iso⟩ ∧
          (R.objOf (φ.app b x)).snd = (B.objOf x).snd) →
        ∀ (b : Scheme.{u}ᵒᵖ) (x₁ x₂ : B.space.obj b),
          φ.app b x₁ = φ.app b x₂ ↔
            ∃ g : b.unop ⟶ P,
              ∃ hsrc0 : (R0rep.objOf (ε.hom.app (op b.unop) g)).fst = (B.objOf x₁).fst,
              ∃ htgt0 : (R0rep.objOf (ε.hom.app (op b.unop) g)).snd = (B.objOf x₂).fst,
              ∃ hsnd : (B.objOf x₁).snd = (B.objOf x₂).snd,
              ∃ hsrc' : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).fst =
                  (B.objOf x₁).fst,
              ∃ htgt' : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).snd =
                  (B.objOf x₂).fst,
              (asIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst)).inv ≫
                  (B.objOf x₁).iso.hom ≫
                  (t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) ≫
                  (B.objOf x₂).iso.inv ≫
                  (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst =
                ((eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj hsrc')).symm ≪≫
                    (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).iso ≪≫
                    eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj htgt')).hom := by
  intro T t B R φ _hφbase hφ b x₁ x₂
  haveI : IsIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst) :=
    hηiso b.unop _
  haveI : IsIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst) :=
    hηiso b.unop _
  have aux : ∀ {aa ab ca cb p q : (schemeStack U').toSchPseudofunctor.obj (.mk (op b.unop))}
      (i : (a0.app ⟨op b.unop⟩).toFunctor.obj aa ≅ (a0.app ⟨op b.unop⟩).toFunctor.obj ab)
      (j : (a'.app ⟨op b.unop⟩).toFunctor.obj ca ≅ (a'.app ⟨op b.unop⟩).toFunctor.obj cb)
      (ha : aa = p) (hb : ab = q) (hc : ca = p) (hd : cb = q),
      (f0.app ⟨op b.unop⟩).toFunctor.map i.hom ≫
          (η.app (.mk (op b.unop))).toNatTrans.app ab =
        (η.app (.mk (op b.unop))).toNatTrans.app aa ≫
          (eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj (ha.trans hc.symm)) ≪≫ j ≪≫
            (eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj
              (hb.trans hd.symm))).symm).hom →
      (f0.app ⟨op b.unop⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj ha)).symm ≪≫ i ≪≫
            eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hb)).hom ≫
          (η.app (.mk (op b.unop))).toNatTrans.app q =
        (η.app (.mk (op b.unop))).toNatTrans.app p ≫
          ((eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj hc)).symm ≪≫ j ≪≫
            eqToIso (congrArg (a'.app ⟨op b.unop⟩).toFunctor.obj hd)).hom := by
    intro aa ab ca cb p q i j ha hb hc hd h
    subst ha
    subst hb
    subst hc
    subst hd
    simpa using h
  constructor
  · intro h
    have hsnd : (B.objOf x₁).snd = (B.objOf x₂).snd := by
      rw [← (hφ b x₁).2, ← (hφ b x₂).2, h]
    have hpoint : R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x₁).fst,
        (B.objOf x₁).snd, (B.objOf x₁).iso⟩ =
        R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x₂).fst,
          (B.objOf x₂).snd, (B.objOf x₂).iso⟩ := by
      rw [← (hφ b x₁).1, ← (hφ b x₂).1, h]
    obtain ⟨E⟩ := (R.pointOf_eq_iff).mp hpoint
    haveI : IsIso E.hom.fst := inferInstance
    set cα : CategoricalPullback (a0.app ⟨op b.unop⟩).toFunctor
        (a0.app ⟨op b.unop⟩).toFunctor :=
      ⟨(B.objOf x₁).fst, (B.objOf x₂).fst, asIso E.hom.fst⟩ with hcα
    set g : b.unop ⟶ P := ε.inv.app (op b.unop) (R0rep.pointOf cα) with hg
    have hεp : ε.hom.app (op b.unop) g = R0rep.pointOf cα :=
      CategoryTheory.Iso.inv_hom_id_app_apply ε (op b.unop) _
    obtain ⟨Φ⟩ : Nonempty (R0rep.objOf (ε.hom.app (op b.unop) g) ≅ cα) :=
      (R0rep.pointOf_eq_iff).mp (by rw [R0rep.pointOf_objOf, hεp])
    have hfsteq : (R0rep.objOf (ε.hom.app (op b.unop) g)).fst = (B.objOf x₁).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.fst
    have hsdeq : (R0rep.objOf (ε.hom.app (op b.unop) g)).snd = (B.objOf x₂).fst := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact Pseudofunctor.ofPresheaf.eq_of_hom Φ.hom.snd
    have htrans0 : ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hfsteq)).symm ≪≫
          (R0rep.objOf (ε.hom.app (op b.unop) g)).iso ≪≫
          eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hsdeq)).hom = E.hom.fst := by
      have hw := Φ.hom.w
      have hf : Φ.hom.fst = eqToHom hfsteq :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      have hg2 : Φ.hom.snd = eqToHom hsdeq :=
        ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj U') _).subsingleton _ _).elim _ _
      rw [hf, hg2] at hw
      simp only [eqToHom_map] at hw
      simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
      refine (cancel_epi (eqToHom (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hfsteq))).mp ?_
      simp only [← Category.assoc, eqToHom_trans]
      rw [show (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hfsteq).trans
          (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hfsteq).symm = rfl from proof_irrel _ _]
      simp only [eqToHom_refl, Category.id_comp]
      exact hw.symm
    have hR0fst : (R0rep.objOf (ε.hom.app (op b.unop) g)).fst = ⟨⟨g ≫ GP.source⟩⟩ := by
      have h1 : R0rep.toSource.app (op b.unop) (ε.hom.app (op b.unop) g) = g ≫ GP.source := by
        have hh := congrFun (congrArg (fun φ => φ.app (op b.unop)) hεs) g
        simpa using hh
      rw [SpaceRep.toSource_app] at h1
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact h1
    have hR0snd : (R0rep.objOf (ε.hom.app (op b.unop) g)).snd = ⟨⟨g ≫ GP.target⟩⟩ := by
      have h1 : R0rep.toBase.app (op b.unop) (ε.hom.app (op b.unop) g) = g ≫ GP.target := by
        have hh := congrFun (congrArg (fun φ => φ.app (op b.unop)) hεt) g
        simpa using hh
      have h2 : R0rep.toBase.app (op b.unop) (ε.hom.app (op b.unop) g) =
          Pseudofunctor.ofPresheaf.objEquiv (op b.unop)
            ((R0rep.objOf (ε.hom.app (op b.unop) g)).snd) := rfl
      rw [h2] at h1
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact h1
    have hR'fst : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).fst =
        ⟨⟨(g ≫ ι) ≫ s'⟩⟩ := by
      have h1 : R'rep.toSource.app (op b.unop) (ε'.hom.app (op b.unop) (g ≫ ι)) =
          (g ≫ ι) ≫ s' := by
        have hh := congrFun (congrArg (fun φ => φ.app (op b.unop)) hε's) (g ≫ ι)
        simpa using hh
      rw [SpaceRep.toSource_app] at h1
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact h1
    have hR'snd : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).snd =
        ⟨⟨(g ≫ ι) ≫ t'⟩⟩ := by
      have h1 : R'rep.toBase.app (op b.unop) (ε'.hom.app (op b.unop) (g ≫ ι)) =
          (g ≫ ι) ≫ t' := by
        have hh := congrFun (congrArg (fun φ => φ.app (op b.unop)) hε't) (g ≫ ι)
        simpa using hh
      have h2 : R'rep.toBase.app (op b.unop) (ε'.hom.app (op b.unop) (g ≫ ι)) =
          Pseudofunctor.ofPresheaf.objEquiv (op b.unop)
            ((R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).snd) := rfl
      rw [h2] at h1
      apply (Pseudofunctor.ofPresheaf.objEquiv (op b.unop)).injective
      exact h1
    have hsrc' : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).fst = (B.objOf x₁).fst := by
      rw [hR'fst, show (g ≫ ι) ≫ s' = g ≫ GP.source by rw [Category.assoc, hGPs],
        ← hR0fst, hfsteq]
    have htgt' : (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).snd = (B.objOf x₂).fst := by
      rw [hR'snd, show (g ≫ ι) ≫ t' = g ≫ GP.target by rw [Category.assoc, hGPt],
        ← hR0snd, hsdeq]
    have hcompat' := aux (R0rep.objOf (ε.hom.app (op b.unop) g)).iso
      (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).iso hfsteq hsdeq hsrc' htgt'
      (hcompat g (hfsteq.trans hsrc'.symm) (hsdeq.trans htgt'.symm))
    rw [htrans0] at hcompat'
    have hEsnd : E.hom.snd = eqToHom hsnd :=
      ((Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj T) _).subsingleton _ _).elim _ _
    have hwE := E.hom.w
    have key : (B.objOf x₁).iso.hom ≫
        (t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) =
        (f0.app ⟨op b.unop⟩).toFunctor.map E.hom.fst ≫ (B.objOf x₂).iso.hom := by
      rw [← hEsnd]
      exact hwE.symm
    have h2 : (B.objOf x₁).iso.hom ≫ ((t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) ≫
          ((B.objOf x₂).iso.inv ≫
            (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst)) =
        (f0.app ⟨op b.unop⟩).toFunctor.map E.hom.fst ≫
          (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst := by
      have hh := congrArg (fun ψ => (ψ ≫ (B.objOf x₂).iso.inv) ≫
        (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst) key
      refine Eq.trans ?_ (Eq.trans hh ?_)
      · exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (fun ψ => (f0.app ⟨op b.unop⟩).toFunctor.map E.hom.fst ≫ ψ)
            (Iso.hom_inv_id_assoc (B.objOf x₂).iso
              ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst))))
    refine ⟨g, hfsteq, hsdeq, hsnd, hsrc', htgt', ?_⟩
    have heta₁ : (asIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst)).inv ≫
        (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst = 𝟙 _ :=
      Iso.inv_hom_id _
    have hh := congrArg (fun ψ => (asIso ((η.app (.mk (op b.unop))).toNatTrans.app
      (B.objOf x₁).fst)).inv ≫ ψ) hcompat'
    simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv] at hh ⊢
    rw [h2]
    simp only [← Category.assoc, heta₁, Category.id_comp] at hh
    simp only [Category.assoc] at hh
    exact hh
  · rintro ⟨g, hsrc0, htgt0, hsnd, hsrc', htgt', heq⟩
    have hcompat' := aux (R0rep.objOf (ε.hom.app (op b.unop) g)).iso
      (R'rep.objOf (ε'.hom.app (op b.unop) (g ≫ ι))).iso hsrc0 htgt0 hsrc' htgt'
      (hcompat g (hsrc0.trans hsrc'.symm) (htgt0.trans htgt'.symm))
    have heta₁ : (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst ≫
        (asIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst)).inv = 𝟙 _ :=
      Iso.hom_inv_id (asIso ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₁).fst))
    have h2 : (B.objOf x₁).iso.hom ≫ ((t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) ≫
          ((B.objOf x₂).iso.inv ≫
            (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst)) =
        (f0.app ⟨op b.unop⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hsrc0)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op b.unop) g)).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj htgt0)).hom ≫
          (η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst := by
      simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv]
        at heq hcompat'
      have hh := congrArg (fun ψ => (η.app (.mk (op b.unop))).toNatTrans.app
        (B.objOf x₁).fst ≫ ψ) heq
      rw [← hcompat'] at hh
      simp only [← Category.assoc, heta₁, Category.id_comp] at hh
      simp only [Category.assoc] at hh
      exact hh
    have h3 : (B.objOf x₁).iso.hom ≫ ((t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) ≫
          (B.objOf x₂).iso.inv) =
        (f0.app ⟨op b.unop⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hsrc0)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op b.unop) g)).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj htgt0)).hom := by
      refine (cancel_mono ((η.app (.mk (op b.unop))).toNatTrans.app (B.objOf x₂).fst)).mp ?_
      simp only [Category.assoc]
      exact h2
    have hw : (f0.app ⟨op b.unop⟩).toFunctor.map
          ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hsrc0)).symm ≪≫
            (R0rep.objOf (ε.hom.app (op b.unop) g)).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj htgt0)).hom ≫
          (B.objOf x₂).iso.hom =
        (B.objOf x₁).iso.hom ≫ (t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) := by
      have hh := congrArg (· ≫ (B.objOf x₂).iso.hom) h3.symm
      refine hh.trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (fun ψ => (B.objOf x₁).iso.hom ≫ ψ)
        ((Category.assoc _ _ _).trans
          ((congrArg (fun ψ => (t.app ⟨op b.unop⟩).toFunctor.map (eqToHom hsnd) ≫ ψ)
            (Iso.inv_hom_id (B.objOf x₂).iso)).trans (Category.comp_id _))))
    have hpoint : R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x₁).fst,
        (B.objOf x₁).snd, (B.objOf x₁).iso⟩ =
        R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x₂).fst,
          (B.objOf x₂).snd, (B.objOf x₂).iso⟩ :=
      (R.pointOf_eq_iff).mpr ⟨CategoricalPullback.mkIso
        ((eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj hsrc0)).symm ≪≫
          (R0rep.objOf (ε.hom.app (op b.unop) g)).iso ≪≫
          eqToIso (congrArg (a0.app ⟨op b.unop⟩).toFunctor.obj htgt0))
        (eqToIso hsnd) hw⟩
    rw [(hφ b x₁).1, (hφ b x₂).1]
    exact hpoint

end HodgeAtoms.Stack
