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
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_small
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_thin
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stacks_04S6_bridge

/-!
# Descent of a representation along the quotient atlas an etale morphism
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack



universe u

/-- Descent of a representation along the quotient atlas (representability half of
`finite_inertia_slice_quotient_map_etale`): in the setup of that node, a representation
`B` of `h_U' ×_X h_T` for the composite `a0 ≫ f0` descends along `a0` to a representation
`R` of `W0 ×_X h_T` for `f0`, with the induced map `φ : B.space ⟶ R.space` over `T`
sending a point to the descended point: `φ x` is the point of `R` attached to the
transported object (first component the image under `a0` of the first component of the
object attached to `x`, second component and isomorphism unchanged), and the second
components agree. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_rep"]
theorem finiteInertia_sliceQuotientMapEtaleRep (X : StackInGroupoids.{u})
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
      ∃ (R : SpaceRep f0 t) (φ : B.space ⟶ R.space),
        φ ≫ R.toBase = B.toBase ∧
        ∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
          φ.app b x = R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
            (B.objOf x).snd, (B.objOf x).iso⟩ ∧
          (R.objOf (φ.app b x)).snd = (B.objOf x).snd := by
  intro T t B
  -- Smallness of the fibre iso classes, from the small child.
  have hsmall : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    finiteInertia_sliceQuotientMapEtaleSmall X U' P GP W0 a0 R0rep ε hεs hεt
      ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
      hcompat T t B
  haveI := hsmall
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ) (c d :
      CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) :=
    fun b c d => finiteInertia_sliceQuotientMapEtaleThin X U' P GP W0 a0 R0rep ε
      hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η
      hηiso hcompat T t b c d
  have hP : Presieve.IsSheaf Scheme.fppfTopology (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
        (v ≫ w) rfl)) :=
    finiteInertia_sliceQuotientMapEtaleSheaf X U' P GP W0 a0 R0rep ε hεs hεt
      ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
      hcompat T t hsmall
  obtain ⟨V, q, hRep⟩ := finiteInertia_sliceQuotientMapEtaleChart X U' P GP W0 a0
    R0rep ε hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt
    f0 η hηiso hcompat T t B hsmall
  obtain ⟨hdiag, U, aU, haUet, haUsurj⟩ :=
    Stacks04S6Bridge.isAlgebraicSpace_of_flat_surjective_spaceRep_chart _ hP V q hRep
  have hAlg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
        (v ≫ w) rfl)) :=
    ⟨(isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).2 hP,
      Spaces.representableDiagonal_iff_diag.2 hdiag,
      ⟨U, aU, haUet, haUsurj⟩⟩
  have hGroupoid : ∀ b : Scheme.{u}ᵒᵖ,
      IsGroupoid (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :=
    fun b => (twoFibreProductStack f0 t).isGroupoid b.unop
  obtain ⟨R⟩ := spaceRep_from_isoClasses f0 t hAlg hGroupoid hthin
  -- The second component of `objOf (pointOf c)` is `c.snd`, by discreteness.
  have hsnd : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      (R.objOf (R.pointOf c)).snd = c.snd := by
    intro b c
    obtain ⟨i⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom i.hom.snd
  refine ⟨R, { app := fun b => TypeCat.ofHom fun x => (R.pointOf
      ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
        (B.objOf x).iso⟩), naturality := ?_ }, ?_, ?_⟩
  · intro b b' v
    ext x
    show R.pointOf ⟨(a0.app ⟨b'⟩).toFunctor.obj (B.objOf (B.space.map v x)).fst,
        (B.objOf (B.space.map v x)).snd, (B.objOf (B.space.map v x)).iso⟩ =
      R.space.map v (R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
        (B.objOf x).snd, (B.objOf x).iso⟩)
    rw [← R.pointOf_restrict]
    apply R.pointOf_eq_iff.mpr
    have hγ : B.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
        (B.objOf x)) = B.space.map v x := by
      rw [SpaceRep.pointOf_restrict, SpaceRep.pointOf_objOf]
    obtain ⟨γ⟩ := B.pointOf_eq_iff.mp (hγ.trans (B.pointOf_objOf _).symm)
    -- Transport along `a0` on fibres over `b'`.
    let TF : CategoricalPullback ((a0.vcomp f0).app ⟨b'⟩).toFunctor
        (t.app ⟨b'⟩).toFunctor ⥤
        CategoricalPullback (f0.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor :=
      { obj := fun o => ⟨(a0.app ⟨b'⟩).toFunctor.obj o.fst, o.snd, o.iso⟩
        map := fun φ => ⟨(a0.app ⟨b'⟩).toFunctor.map φ.fst, φ.snd, φ.w⟩
        map_id := fun o => by ext <;> simp
        map_comp := fun φ ψ => by ext <;> simp }
    have hvcomp : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
        ((a0.vcomp f0).naturality v.toLoc).hom.toNatTrans.app y =
        (f0.app ⟨b'⟩).toFunctor.map
          ((a0.naturality v.toLoc).hom.toNatTrans.app y) ≫
          (f0.naturality v.toLoc).hom.toNatTrans.app
            ((a0.app ⟨b⟩).toFunctor.obj y) := by
      intro y
      let m := (f0.app ⟨b'⟩).toFunctor.map ((a0.naturality v.toLoc).hom.toNatTrans.app y)
      let n := (f0.naturality v.toLoc).hom.toNatTrans.app ((a0.app ⟨b⟩).toFunctor.obj y)
      first
      | change (𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _) = m ≫ n
      | change (𝟙 _ ≫ m ≫ n ≫ 𝟙 _) = m ≫ n
      | change (((𝟙 _ ≫ m) ≫ 𝟙 _) ≫ n) ≫ 𝟙 _ = m ≫ n
      simp only [Category.id_comp, Category.comp_id]
    have commIso : TF.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
        (B.objOf x)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj
          ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
            (B.objOf x).iso⟩ :=
      CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app (B.objOf x).fst)
        (Iso.refl _) (by
          show (f0.app ⟨b'⟩).toFunctor.map
              ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app (B.objOf x).fst).hom ≫
            (TauCeti.Stack.twoFiberProduct.mapIso f0 t v
              ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
                (B.objOf x).iso⟩).hom =
            (TauCeti.Stack.twoFiberProduct.mapIso (a0.vcomp f0) t v (B.objOf x)).hom ≫
              (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
          simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom]
          rw [hvcomp]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
          all_goals rfl)
    exact ⟨(TF.mapIso γ).symm ≪≫ commIso⟩
  · ext b x
    show R.toBase.app b (R.pointOf ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
      (B.objOf x).snd, (B.objOf x).iso⟩) = B.toBase.app b x
    rw [SpaceRep.toBase_app, SpaceRep.toBase_app, hsnd]
  · intro b x
    exact ⟨rfl, hsnd _⟩

end HodgeAtoms.Stack
