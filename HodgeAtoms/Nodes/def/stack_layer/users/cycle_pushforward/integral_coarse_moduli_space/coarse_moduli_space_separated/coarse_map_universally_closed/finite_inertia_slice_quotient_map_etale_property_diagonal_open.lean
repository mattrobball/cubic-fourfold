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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.etale_presentation_diagonal_open_of_relation_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_property_diagonal_open_relation_open
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import StacksFrontier.AlgebraicGeometry.Spaces.CoveringSieveDescent
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Étaleness of a descended representation along the quotient atlas
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The diagonal of a descended representation is an open immersion on charts: for every étale presentation of `R.space`, the diagonal of the corresponding scheme morphism to `T` is an open immersion (the locus where two descended points agree is the preimage of the open subgroupoid `P` in the relation `R'`, hence open, and openness descends along the flat surjective chart maps given by `φ`). -/
@[blueprint "finite_inertia_slice_quotient_map_etale_property_diagonal_open"]
theorem finiteInertia_sliceQuotientMapEtalePropertyDiagonalOpen (X : StackInGroupoids.{u})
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
        ∀ (π : EtalePresentation R.space),
          IsOpenImmersion (pullback.diagonal (yoneda.preimage (π.a ≫ R.toBase))) := by
  intro T t B R φ hφbase hφpt π
  set r : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hrdef
  have hrbase : π.a ≫ R.toBase = yoneda.map r := by
    simp [hrdef]
  have hrr : π.isEtaleAtlas.relativelyRepresentable.fst' π.a ≫ r =
      π.isEtaleAtlas.relativelyRepresentable.snd π.a ≫ r := by
    apply yoneda.map_injective
    simp only [CategoryTheory.Functor.map_comp, ← hrbase,
      π.isEtaleAtlas.relativelyRepresentable.map_fst']
    simp only [← Category.assoc,
      π.isEtaleAtlas.relativelyRepresentable.w]
  set ψ : π.isEtaleAtlas.relativelyRepresentable.pullback π.a ⟶ pullback r r :=
    pullback.lift (π.isEtaleAtlas.relativelyRepresentable.fst' π.a)
      (π.isEtaleAtlas.relativelyRepresentable.snd π.a) hrr with hψdef
  have hψ₁ : ψ ≫ pullback.fst r r =
      π.isEtaleAtlas.relativelyRepresentable.fst' π.a := by
    simp [hψdef]
  have hψ₂ : ψ ≫ pullback.snd r r =
      π.isEtaleAtlas.relativelyRepresentable.snd π.a := by
    simp [hψdef]
  obtain ⟨UB, aB, haB⟩ := B.isAlgebraicSpace.exists_etaleAtlas
  set πB : EtalePresentation B.space := ⟨UB, aB, haB⟩ with hπB
  obtain ⟨W, p, hflatp, hlfpp, hsurjp, x₁, x₂, -, -, hsnd, w, hsrc', htgt', -,
    α, hα⟩ :=
    finiteInertia_sliceQuotientMapEtalePropertyDiagonalOpenRelationOpen
      X U' P GP W0 a0 R0rep ε hεs hεt ha0 ha0surj hmatch0 a' ha' R'rep R' ε' s' t'
      hε's hε't GR' hGR's hGR't hmatch' ι hι hGPs hGPt hunit hinv hcomp f0 η hηiso
      hcompat T t B R φ hφbase hφpt π πB ψ hψ₁ hψ₂
  haveI hopen : IsOpenImmersion (pullback.snd ψ p) :=
    MorphismProperty.of_isPullback hα hι
  haveI : MorphismProperty.DescendsAlong
      (MorphismProperty.monomorphisms Scheme.{u})
      (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} :
        MorphismProperty Scheme.{u}) :=
    Stacks.AlgebraicGeometry.monomorphisms_descendsAlong_fppf
  have hQ : (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} :
      MorphismProperty Scheme.{u}) p :=
    ⟨⟨hsurjp, hflatp⟩, hlfpp⟩
  haveI := hopen
  haveI hflatψ : Flat ψ :=
    MorphismProperty.of_pullback_snd_of_descendsAlong hQ inferInstance
  haveI hlfpψ : LocallyOfFinitePresentation ψ :=
    MorphismProperty.of_pullback_snd_of_descendsAlong hQ inferInstance
  haveI hmonoψ : Mono ψ := by
    have h : MorphismProperty.monomorphisms Scheme.{u} ψ :=
      MorphismProperty.of_pullback_snd_of_descendsAlong hQ inferInstance
    exact h
  have hψopen : IsOpenImmersion ψ := IsOpenImmersion.of_flat_of_mono ψ
  exact etalePresentation_diagonalOpen_of_relationOpen π r ψ hψ₁ hψ₂ hψopen

end HodgeAtoms.Stack
