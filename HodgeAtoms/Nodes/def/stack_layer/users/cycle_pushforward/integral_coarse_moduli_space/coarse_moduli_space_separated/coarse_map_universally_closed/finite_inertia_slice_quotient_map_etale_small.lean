module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_thin
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.locally_finite_type_boundedness
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Smallness of iso classes in the fibres of `W0 ×_X h_T`
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- u-smallness of the isomorphism classes in each fibre of `W0 ×_X h_T`: in
the setup of `finite_inertia_slice_quotient_map_etale_sheaf`, given a
representation `B` of the composite `h_U' ×_X h_T`, the isomorphism classes in
the fibre over any scheme `b` form a `u`-small set. The unshrunk presheaf of
isomorphism classes receives a locally surjective map from `B.space` lifted to
`Type (u + 1)`: an object over `S` lifts to the atlas `a0` along the flat
locally finitely presented surjection of
`finiteInertia_sliceQuotientMapEtaleFaithful`, giving a `B`-point over the
cover. The target is separated by thinness of the fibres and descent for
morphisms in the 2-fibre product prestack, so cofinal small covers for the
fppf topology (`HasCofinalSmallCovers.small_obj`) give smallness. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_small"]
theorem finiteInertia_sliceQuotientMapEtaleSmall (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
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
      (B : SpaceRep (a0.vcomp f0) t) (b : Scheme.{u}ᵒᵖ),
      Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  intro T t B b
  classical
  -- The family of fibre categories and restriction functors.
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} f0 t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w :=
    fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w (v ≫ w) rfl
  -- The unshrunk presheaf of isomorphism classes, valued in `Type (u + 1)`.
  let F : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) :=
    { obj := fun b => Quotient (isIsomorphicSetoid (D b))
      map := fun v => TypeCat.ofHom (Quotient.map (fun c => (M v).obj c)
        (fun a a' h => ⟨(M v).mapIso h.some⟩))
      map_id := fun b => by
        apply ConcreteCategory.hom_ext
        intro x
        induction x using Quotient.inductionOn with
        | _ c => exact Quotient.sound ⟨(mId b).app c⟩
      map_comp := fun v w => by
        apply ConcreteCategory.hom_ext
        intro x
        induction x using Quotient.inductionOn with
        | _ c => exact Quotient.sound ⟨(mComp v w).app c⟩ }
  -- `B.space` lifted to `Type (u + 1)`.
  let Ppre : Scheme.{u}ᵒᵖ ⥤ Type (u + 1) :=
    { obj := fun b => ULift.{u + 1} (B.space.obj b)
      map := fun v => TypeCat.ofHom (ULift.map (B.space.map v))
      map_id := fun b => by
        ext ⟨x⟩
        simp
      map_comp := fun v w => by
        ext ⟨x⟩
        simp [B.space.map_comp] }
  -- Transport of objects from the composite pullback to the `f0`-pullback.
  let TF : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤ D b :=
    fun b =>
      { obj := fun o => ⟨(a0.app ⟨b⟩).toFunctor.obj o.fst, o.snd, o.iso⟩
        map := fun φ => ⟨(a0.app ⟨b⟩).toFunctor.map φ.fst, φ.snd, φ.w⟩
        map_id := fun _ => by ext <;> simp <;> rfl
        map_comp := fun _ _ => by ext <;> simp <;> rfl }
  have hvcomp : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩),
      ((a0.vcomp f0).naturality v.toLoc).hom.toNatTrans.app y =
        (f0.app ⟨b'⟩).toFunctor.map
          ((a0.naturality v.toLoc).hom.toNatTrans.app y) ≫
          (f0.naturality v.toLoc).hom.toNatTrans.app
            ((a0.app ⟨b⟩).toFunctor.obj y) := by
    intro b b' v y
    let m := (f0.app ⟨b'⟩).toFunctor.map ((a0.naturality v.toLoc).hom.toNatTrans.app y)
    let n := (f0.naturality v.toLoc).hom.toNatTrans.app ((a0.app ⟨b⟩).toFunctor.obj y)
    first
    | change (𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _) = m ≫ n
    | change (𝟙 _ ≫ m ≫ n ≫ 𝟙 _) = m ≫ n
    | change (((𝟙 _ ≫ m) ≫ 𝟙 _) ≫ n) ≫ 𝟙 _ = m ≫ n
    simp only [Category.id_comp, Category.comp_id]
  have commIso : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c : CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Nonempty ((TF b').obj
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj c) ≅
        (M v).obj ((TF b).obj c)) := by
    intro b b' v c
    refine ⟨CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app c.fst) (Iso.refl _) ?_⟩
    show (f0.app ⟨b'⟩).toFunctor.map
        ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app c.fst).hom ≫
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f0 t v
        ⟨(a0.app ⟨b⟩).toFunctor.obj c.fst, c.snd, c.iso⟩).hom =
      (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} (a0.vcomp f0) t v c).hom ≫
        (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
    simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom]
    rw [hvcomp]
    erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
    all_goals rfl
  -- The comparison map from `B.space` to the iso-class presheaf.
  let φ : Ppre ⟶ F :=
    { app := fun b => TypeCat.ofHom (fun p => Quotient.mk _ ((TF b).obj (B.objOf p.down)))
      naturality := by
        intro b b' v
        ext ⟨p⟩
        show Quotient.mk _ ((TF b').obj (B.objOf (B.space.map v p))) =
          Quotient.mk _ ((M v).obj ((TF b).obj (B.objOf p)))
        have hγ : B.pointOf (B.objOf (B.space.map v p)) =
            B.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
              (B.objOf p)) := by
          rw [SpaceRep.pointOf_objOf, SpaceRep.pointOf_restrict,
            SpaceRep.pointOf_objOf]
        obtain ⟨γ⟩ := B.pointOf_eq_iff.mp hγ
        exact Quotient.sound ⟨(TF b').mapIso γ ≪≫ (commIso v (B.objOf p)).some⟩ }
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ) (c d : D b), Subsingleton (c ⟶ d) :=
    fun b c d => finiteInertia_sliceQuotientMapEtaleThin X U' P GP W0 a0 R0rep ε
      hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
      hcompat T t b c d
  -- Separatedness: local isos are compatible (thinness) and glue (prestack).
  have hsep : CategoryTheory.Presieve.IsSeparated Scheme.fppfTopology F := by
    intro S R hR x s t' hs ht'
    obtain ⟨c, rfl⟩ := Quotient.exists_rep s
    obtain ⟨d, rfl⟩ := Quotient.exists_rep t'
    apply Quotient.sound
    haveI : (twoFibreProductStack f0 t).toSchPseudofunctor.IsStack
        Scheme.fppfTopology := (twoFibreProductStack f0 t).isStack
    have hex : ∀ {Z : Scheme.{u}} (g : Z ⟶ S) (hg : R g),
        Nonempty (((M g.op).obj c) ≅ ((M g.op).obj d)) := by
      intro Z g hg
      have hgg : (Quotient.mk _ ((M g.op).obj c) : Quotient (isIsomorphicSetoid (D (op Z)))) =
          Quotient.mk _ ((M g.op).obj d) := (hs g hg).trans (ht' g hg).symm
      exact Quotient.eq.mp hgg
    have ι : ∀ {Z : Scheme.{u}} (g : Z ⟶ S) (hg : R g),
        ((M g.op).obj c) ≅ ((M g.op).obj d) :=
      fun g hg => (hex g hg).some
    obtain ⟨ψ, hψ⟩ := CategoryTheory.Pseudofunctor.IsPrestack.exists_map_eq
      (F := (twoFibreProductStack f0 t).toSchPseudofunctor) hR
      (fun {Z} g hg => (ι g hg).hom)
      (by
        intro Z g hg Z' h g' hg' e
        exact (hthin (op Z') _ _).allEq _ _)
    haveI hψiso : IsIso ψ := by
      refine CategoryTheory.Pseudofunctor.IsPrestack.isIso_of_isIso_map
        (F := (twoFibreProductStack f0 t).toSchPseudofunctor) hR ψ ?_
      intro Z g hg
      rw [hψ g hg]
      exact ⟨⟨(ι g hg).inv, Iso.hom_inv_id _, Iso.inv_hom_id _⟩⟩
    obtain ⟨ψinv, hψ1, hψ2⟩ := hψiso.out
    exact ⟨⟨ψ, ψinv, hψ1, hψ2⟩⟩
  -- Local lift of an arbitrary object to the atlas along an fppf cover.
  have lift : ∀ {b : Scheme.{u}} (w : W0.toSchPseudofunctor.obj ⟨op b⟩),
      ∃ (V : Scheme.{u}) (q : V ⟶ b) (m : V ⟶ U'),
        Nonempty (((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj w ≅
          (a0.app ⟨op V⟩).toFunctor.obj (⟨⟨m⟩⟩ :
            (schemeStack U').toSchPseudofunctor.obj (.mk (op V))))) ∧
        Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q := by
    intro b w
    obtain ⟨S, hSsurj⟩ := ha0surj.2.2 b (pointTrans W0.toSchPseudofunctor b w)
    obtain ⟨S', hS'⟩ := ha0.2.2 b (pointTrans W0.toSchPseudofunctor b w)
    obtain ⟨φS, hφS⟩ := spaceRep_space_iso S S'
    have hflatS : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) S.toBase := by
      obtain ⟨π', hπ'⟩ := hS'
      refine ⟨⟨π'.U, π'.a ≫ φS.inv, π'.isEtaleAtlas.comp_iso φS.symm⟩, ?_⟩
      have heq : (π'.a ≫ φS.inv) ≫ S.toBase = π'.a ≫ S'.toBase := by
        simp only [← hφS, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
      rw [heq]
      exact hπ'
    have hflatSome : HoldsViaSome @Flat S.toBase := by
      obtain ⟨π, hπ⟩ := hflatS
      exact ⟨π, hπ.1⟩
    have hlfpSome : HoldsViaSome @LocallyOfFinitePresentation S.toBase := by
      obtain ⟨π, hπ⟩ := hflatS
      exact ⟨π, hπ.2⟩
    have hflatEvery : HoldsViaEvery @Flat S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl)))
        S.isAlgebraicSpace S.toBase).mp hflatSome
    have hlfpEvery : HoldsViaEvery @LocallyOfFinitePresentation S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        S.isAlgebraicSpace S.toBase).mp hlfpSome
    have hsurjEvery : HoldsViaEvery @Surjective S.toBase :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        S.isAlgebraicSpace S.toBase).mp hSsurj
    obtain ⟨V, aV, haV⟩ := S.isAlgebraicSpace.exists_etaleAtlas
    set πS : EtalePresentation S.space := ⟨V, aV, haV⟩ with hπS
    set q : V ⟶ b := yoneda.preimage (aV ≫ S.toBase) with hqdef
    have hqflat : Flat q :=
      (holdsViaEvery_iff_forall S.toBase).mp hflatEvery πS
    have hqlfp : LocallyOfFinitePresentation q :=
      (holdsViaEvery_iff_forall S.toBase).mp hlfpEvery πS
    have hqsurj : Surjective q :=
      (holdsViaEvery_iff_forall S.toBase).mp hsurjEvery πS
    set sV := aV.app (op V) (𝟙 V) with hsV
    set cS := S.objOf sV with hcS
    set m := Pseudofunctor.ofPresheaf.objEquiv (op V) cS.fst with hm
    have hfst : cS.fst = ⟨⟨m⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      rfl
    have hsndobj : Pseudofunctor.ofPresheaf.objEquiv (op V) cS.snd = q := by
      have h1 : S.toBase.app (op V) sV = q := by
        rw [hqdef, hsV]
        have hpre : yoneda.preimage (aV ≫ S.toBase) =
            yonedaEquiv (aV ≫ S.toBase) := by
          rw [← yonedaEquiv_yoneda_map (yoneda.preimage (aV ≫ S.toBase)),
            Functor.map_preimage]
        rw [hpre, CategoryTheory.yonedaEquiv_apply]
        rfl
      have h2 : S.toBase.app (op V) sV =
          Pseudofunctor.ofPresheaf.objEquiv (op V) cS.snd := rfl
      rw [h2] at h1
      exact h1
    have hsnd : cS.snd = ⟨⟨q⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op V)).injective
      rw [hsndobj]
      rfl
    refine ⟨V, q, m, ⟨?_⟩, hqflat, hqlfp, hqsurj⟩
    exact ((eqToIso (congrArg (a0.app ⟨op V⟩).toFunctor.obj hfst)).symm ≪≫
      cS.iso ≪≫
      eqToIso (congrArg ((pointTrans W0.toSchPseudofunctor b w).app ⟨op V⟩).toFunctor.obj
        hsnd)).symm
  -- Local surjectivity of `φ`.
  have hloc : CategoryTheory.Presheaf.IsLocallySurjective Scheme.fppfTopology φ := by
    refine ⟨fun {S} s => ?_⟩
    obtain ⟨c, rfl⟩ := Quotient.exists_rep s
    obtain ⟨V, q, m, ⟨e⟩, hf, hl, hs⟩ := lift c.fst
    haveI : Flat q := hf
    haveI : LocallyOfFinitePresentation q := hl
    haveI : Surjective q := hs
    have hcover : Sieve.ofArrows (fun _ : Unit => V) (fun _ => q) ∈
        Scheme.fppfTopology S := by
      have hmem : Presieve.ofArrows (fun _ : Unit => V) (fun _ => q) ∈
          Scheme.fppfPrecoverage S := by
        rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
        refine ⟨fun x => ⟨⟨⟩, ?_⟩, fun _ => ⟨inferInstance, inferInstance⟩⟩
        obtain ⟨y, hy⟩ := AlgebraicGeometry.Surjective.surj (f := q) x
        exact ⟨y, hy⟩
      exact CategoryTheory.Precoverage.generate_mem_toGrothendieck hmem
    refine Scheme.fppfTopology.superset_covering ?_ hcover
    rw [CategoryTheory.Sieve.ofArrows_le_iff]
    intro _
    set dV : CategoricalPullback ((a0.vcomp f0).app ⟨op V⟩).toFunctor
        (t.app ⟨op V⟩).toFunctor :=
      ⟨⟨⟨m⟩⟩,
        ((schemeStack T).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj c.snd,
        (f0.app ⟨op V⟩).toFunctor.mapIso e.symm ≪≫
          ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).app c.fst) ≪≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso c.iso ≪≫
          (((Cat.Hom.toNatIso (t.naturality q.op.toLoc)).app c.snd).symm)⟩ with hdV
    refine ⟨ULift.up (B.pointOf dV), ?_⟩
    refine Quotient.sound ⟨?_⟩
    have θ := (B.pointOf_eq_iff.mp (B.pointOf_objOf (B.pointOf dV))).some
    refine (TF (op V)).mapIso θ ≪≫ ?_
    refine CategoricalPullback.mkIso e.symm (Iso.refl _) ?_
    show (f0.app ⟨op V⟩).toFunctor.map e.symm.hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f0 t q.op c).hom =
      ((f0.app ⟨op V⟩).toFunctor.mapIso e.symm ≪≫
        ((Cat.Hom.toNatIso (f0.naturality q.op.toLoc)).app c.fst) ≪≫
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.mapIso c.iso ≪≫
        (((Cat.Hom.toNatIso (t.naturality q.op.toLoc)).app c.snd).symm)).hom ≫
        (t.app ⟨op V⟩).toFunctor.map (𝟙 _)
    simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  haveI : CategoryTheory.Presheaf.IsLocallySurjective Scheme.fppfTopology φ := hloc
  haveI : ∀ X : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Ppre.obj X) := fun X =>
    inferInstanceAs (Small.{u, u + 1} (ULift.{u + 1} (B.space.obj X)))
  exact CategoryTheory.GrothendieckTopology.HasCofinalSmallCovers.small_obj
    (J := Scheme.fppfTopology) φ hsep b

end HodgeAtoms.Stack
