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
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_phi_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_flat_lfp_descends
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_diagonal_open
import StacksFrontier.AlgebraicGeometry.Descent.EtaleFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Diagonal

/-!
# Étaleness of a descended representation along the quotient atlas
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Étaleness of a descended representation (property half of
`finite_inertia_slice_quotient_map_etale`): in the setup of that node, if `B` represents
`h_U' ×_X h_T` for the composite `a0 ≫ f0` with projection flat, locally of finite
presentation and locally quasi-finite on some étale presentation, `R` represents
`W0 ×_X h_T` for `f0`, and `φ : B.space ⟶ R.space` over `T` sends each point `x` to the
point of `R` attached to the transported object (first component via `a0`, second
component and isomorphism unchanged, second components agreeing), then the projection
of `R` is étale on some étale
presentation: the descended representation is the one induced by the open subgroupoid
inclusion `ι : P ⟶ R'`, followed by `[U'/R'] ⟶ X` (Tags 0DU2). -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property"]
theorem finiteInertia_sliceQuotientMapEtaleProperty (X : StackInGroupoids.{u})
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
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @LocallyQuasiFinite) B.toBase →
      ∀ (R : SpaceRep f0 t) (φ : B.space ⟶ R.space),
        φ ≫ R.toBase = B.toBase →
        (∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
          φ.app b x = R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
            (B.objOf x).snd, (B.objOf x).iso⟩ ∧
          (R.objOf (φ.app b x)).snd = (B.objOf x).snd) →
        HoldsViaSome @Etale R.toBase := by
  intro T t B hB R φ hφ hpts
  have hchart := finiteInertia_sliceQuotientMapEtalePropertyPhiChart X U' P GP W0 a0
    R0rep ε hεs hεt ha0 ha0surj hmatch0 a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's
    hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat T t B R φ hφ hpts
  have hB' : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) B.toBase := by
    obtain ⟨πB, hπB⟩ := hB
    exact ⟨πB, hπB.1⟩
  have hRR : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace R.space := R.isAlgebraicSpace
  have hflatlfp : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) R.toBase :=
    holdsViaSome_flat_lfp_of_phi_chart hRR B.toBase R.toBase φ hφ hchart hB'
  obtain ⟨VR, aR, haR⟩ := hRR.exists_etaleAtlas
  have hflat_some : HoldsViaSome @Flat R.toBase := by
    obtain ⟨π1, hπ1⟩ := hflatlfp
    exact ⟨π1, hπ1.1⟩
  have hlfp_some : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
    obtain ⟨π1, hπ1⟩ := hflatlfp
    exact ⟨π1, hπ1.2⟩
  have hflat : Flat (yoneda.preimage (aR ≫ R.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) hRR R.toBase).mp hflat_some
      ⟨VR, aR, haR⟩
  have hlfp : LocallyOfFinitePresentation (yoneda.preimage (aR ≫ R.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hRR R.toBase).mp
      hlfp_some ⟨VR, aR, haR⟩
  have hdiag : IsOpenImmersion (pullback.diagonal (yoneda.preimage (aR ≫ R.toBase))) :=
    finiteInertia_sliceQuotientMapEtalePropertyDiagonalOpen X U' P GP W0 a0
      R0rep ε hεs hεt ha0 ha0surj hmatch0 a' ha' R'rep R' ε' s' t' hε's hε't GR' hGR's
      hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso hcompat T t B R φ hφ hpts
      ⟨VR, aR, haR⟩
  haveI : LocallyOfFinitePresentation (yoneda.preimage (aR ≫ R.toBase)) := hlfp
  haveI : LocallyOfFiniteType (yoneda.preimage (aR ≫ R.toBase)) := inferInstance
  haveI : IsOpenImmersion (pullback.diagonal (yoneda.preimage (aR ≫ R.toBase))) := hdiag
  have huns : Stacks.AlgebraicGeometry.Unramified (yoneda.preimage (aR ≫ R.toBase)) :=
    Stacks.AlgebraicGeometry.Unramified.of_isOpenImmersion_diagonal _
  have het : Etale (yoneda.preimage (aR ≫ R.toBase)) :=
    (Stacks.AlgebraicGeometry.etale_iff_flat_and_locallyOfFinitePresentation_and_unramified _).mpr
      ⟨⟨hflat, hlfp⟩, huns⟩
  exact ⟨⟨VR, aR, haR⟩, het⟩

end HodgeAtoms.Stack
