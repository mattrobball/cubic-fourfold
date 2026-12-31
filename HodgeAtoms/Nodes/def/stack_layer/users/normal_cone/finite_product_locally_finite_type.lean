module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.iterated_product_smooth_projections
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

/-!
# A finite relative 2-fibre product over a smooth algebraic stack is locally of finite type

New-layer restatement of the old `finiteProductLocallyFiniteType`, stated there over `Spec ℂ` at
universe 0. The statement is about finiteness over the base, so it keeps a base: here any scheme
`B` (nothing in it uses the complex numbers). The stack `S` is a stack over `B`, the schemes
`P i` and the algebraic space `X` are over `B`, and the maps `h_{P i} → S` and `X → S` are maps
of stacks over `B` (`StackOver.Hom`).
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of stacks from the discrete stack of an algebraic space to the stack of a scheme,
representable by algebraic spaces with property `P`, has `P` on its underlying morphism of
presheaves: the algebraic space representing the 2-fibre product along the identity of the
target is isomorphic to the source presheaf, and the projections agree. -/
theorem holdsViaSome_homOfStrongTrans {X : AlgSpace.{u}} {T : Scheme.{u}}
    {P : MorphismProperty Scheme.{u}}
    (f : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (h : IsRepresentableWith (HoldsViaSome P) f) :
    HoldsViaSome P (homOfStrongTrans f) := by
  classical
  obtain ⟨R, hR⟩ := h.2.2 T
    (Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor))
  set F := AlgSpace.toPresheaf.obj X with hF
  -- homs in the discrete fibres are unique, and objects are their points
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  have ptEq : ∀ {A : Type u} {M N : ULift.{u + 1} (Discrete A)},
      M.down.as = N.down.as → M = N := by
    intro A M N h
    cases M with | up m => cases N with | up n =>
    cases m with | mk m => cases n with | mk n => cases h; rfl
  -- the second point of a pullback object is forced by its first point
  have ptSnd : ∀ (b : Scheme.{u}ᵒᵖ) (c : CategoricalPullback (f.app ⟨b⟩).toFunctor
        ((Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)).app ⟨b⟩).toFunctor),
      (homOfStrongTrans f).app b c.fst.down.as = pt (yoneda.obj T) c.snd := by
    intro b c
    have h1 : pt (yoneda.obj T) ((f.app ⟨b⟩).toFunctor.obj c.fst) =
        pt (yoneda.obj T) (((Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)).app ⟨b⟩).toFunctor.obj c.snd) :=
      hom_eq (yoneda.obj T) c.iso.hom
    have h2 : (homOfStrongTrans f).app b c.fst.down.as =
        pt (yoneda.obj T) ((f.app ⟨b⟩).toFunctor.obj c.fst) := rfl
    have h3 : pt (yoneda.obj T)
          ((Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)).app ⟨b⟩ |>.toFunctor.obj
            c.snd) =
        pt (yoneda.obj T) c.snd := rfl
    exact h2.trans (h1.trans h3)
  -- the forward map with all its properties
  have hmain : ∃ fwd : ∀ b : Scheme.{u}ᵒᵖ, R.space.obj b → F.obj b,
      (∀ (b b' : Scheme.{u}ᵒᵖ) (u : b ⟶ b') (r : R.space.obj b),
          F.map u (fwd b r) = fwd b' (R.space.map u r)) ∧
      (∀ (b : Scheme.{u}ᵒᵖ) (r : R.space.obj b),
          (homOfStrongTrans f).app b (fwd b r) = R.toBase.app b r) ∧
      (∀ (b : Scheme.{u}ᵒᵖ), Function.Bijective (fwd b)) := by
    refine ⟨fun b r => ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst.down.as,
      ?_, ?_, ?_⟩
    · intro b b' u r
      show (AlgSpace.toPresheaf.obj X).map u
          ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst.down.as =
        ((R.equiv b').obj
          (⟨⟨R.space.map u r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b')))).fst.down.as
      have hγ := (R.naturality u).hom.app
        (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))
      have hpts : ((R.equiv b').obj
            (⟨⟨R.space.map u r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b')))).fst.down.as =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)) u).obj
            ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))).fst).down.as :=
        Discrete.eq_of_hom (show
            (show ULift.{u + 1} (Discrete (F.obj b')) from
              ((R.equiv b').obj
                (⟨⟨R.space.map u r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b')))).fst).down ⟶
            (show ULift.{u + 1} (Discrete (F.obj b')) from
              (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)) u).obj
                ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))).fst)).down from
          hγ.fst)
      rw [hpts]
      rfl
    · intro b r
      exact ptSnd b ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
    · intro b
      constructor
      · intro r r' hrr'
        have e1 : ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst.down.as =
            ((R.equiv b).obj (⟨⟨r'⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst.down.as :=
          hrr'
        have e2 : pt (yoneda.obj T)
              ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).snd =
            pt (yoneda.obj T)
              ((R.equiv b).obj (⟨⟨r'⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).snd := by
          rw [← ptSnd b ((R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))),
            ← ptSnd b ((R.equiv b).obj (⟨⟨r'⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))), e1]
        have hγ : (R.equiv b).obj (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))) ≅
            (R.equiv b).obj (⟨⟨r'⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))) :=
          CategoricalPullback.mkIso
            ⟨homOfEq (AlgSpace.toPresheaf.obj X) e1, homOfEq (AlgSpace.toPresheaf.obj X) e1.symm,
              hsub _ _, hsub _ _⟩
            ⟨homOfEq (yoneda.obj T) e2, homOfEq (yoneda.obj T) e2.symm,
              hsub _ _, hsub _ _⟩
            (hsub _ _)
        obtain ⟨φ, hφ⟩ := (R.isEquivalence b).full.map_surjective hγ.hom
        exact Discrete.eq_of_hom (show
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              (⟨⟨r⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).down ⟶
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              (⟨⟨r'⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).down from
          φ)
      · intro x
        obtain ⟨y, hy⟩ := (R.isEquivalence b).essSurj.mem_essImage
          (⟨(⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (F.obj b))),
            (f.app ⟨b⟩).toFunctor.obj (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (F.obj b))),
            Iso.refl _⟩ :
          CategoricalPullback (f.app ⟨b⟩).toFunctor ((Pseudofunctor.StrongTrans.id ((schemeStack T).toSchPseudofunctor)).app ⟨b⟩).toFunctor)
        refine ⟨y.down.as, ?_⟩
        exact hy.elim fun hIso => by
          have hpt : ((R.equiv b).obj
                (⟨⟨y.down.as⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst.down.as = x :=
            Discrete.eq_of_hom (show
                (show ULift.{u + 1} (Discrete (F.obj b)) from
                  ((R.equiv b).obj
                    (⟨⟨y.down.as⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b)))).fst).down ⟶
                (show ULift.{u + 1} (Discrete (F.obj b)) from
                  (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (F.obj b)))).down from
              CategoricalPullback.Hom.fst hIso.hom)
          exact hpt
  obtain ⟨fwd, hrest⟩ := hmain
  obtain ⟨hfwdNat, hfwdKey, hfwdBij⟩ := hrest
  have fwdInj : ∀ (b : Scheme.{u}ᵒᵖ) (r r' : R.space.obj b), fwd b r = fwd b r' → r = r' :=
    fun b r r' h => (hfwdBij b).1 h
  have fwdSurj : ∀ (b : Scheme.{u}ᵒᵖ) (x : F.obj b), ∃ r, fwd b r = x := fun b x =>
    (hfwdBij b).2 x
  -- the inverse map, canonical through the forward map
  let ρi : ∀ b : Scheme.{u}ᵒᵖ, F.obj b → R.space.obj b := fun b x =>
    (fwdSurj b x).choose
  have hρi : ∀ (b : Scheme.{u}ᵒᵖ) (x : F.obj b), fwd b (ρi b x) = x :=
    fun b x => (fwdSurj b x).choose_spec
  have ρiNat : ∀ (b b' : Scheme.{u}ᵒᵖ) (u : b ⟶ b') (x : F.obj b),
      R.space.map u (ρi b x) = ρi b' (F.map u x) := by
    intro b b' u x
    exact fwdInj b' _ _ (by rw [← hfwdNat b b' u, hρi, hρi])
  have key : ∃ ρ : R.space ≅ AlgSpace.toPresheaf.obj X,
      ρ.hom ≫ homOfStrongTrans f = R.toBase := by
    refine ⟨Iso.mk
      (show R.space ⟶ AlgSpace.toPresheaf.obj X from
        { app b := TypeCat.ofHom fun r => fwd b r
          naturality b b' u := by
            ext r
            exact (hfwdNat b b' u r).symm })
      (show AlgSpace.toPresheaf.obj X ⟶ R.space from
        { app b := TypeCat.ofHom fun x => ρi b x
          naturality b b' u := by
            ext x
            exact (ρiNat b b' u x).symm })
      (by ext b r
          show ρi b (fwd b r) = r
          exact fwdInj b _ _ (by rw [hρi]))
      (by ext b x; exact hρi b x), ?_⟩
    ext b r
    exact hfwdKey b r
  obtain ⟨ρ, hρ⟩ := key
  obtain ⟨πR, hπR⟩ := hR
  refine ⟨⟨πR.U, πR.a ≫ ρ.hom, πR.isEtaleAtlas.comp_iso ρ⟩, ?_⟩
  have hcomp : yoneda.preimage ((πR.a ≫ ρ.hom) ≫ homOfStrongTrans f) =
      yoneda.preimage (πR.a ≫ R.toBase) := by
    apply Functor.map_injective yoneda
    have e1 : yoneda.map (yoneda.preimage ((πR.a ≫ ρ.hom) ≫ homOfStrongTrans f)) =
        πR.a ≫ (ρ.hom ≫ homOfStrongTrans f) := by
      rw [Functor.map_preimage]
      exact Category.assoc _ _ _
    rw [e1, hρ, Functor.map_preimage]
  rw [hcomp]
  exact hπR

/-- Let `S` be an algebraic stack over a scheme `B`, smooth over `B`, with a smooth atlas
locally of finite type over `B`; let `P i` (`i ∈ I`, `I` finite and nonempty) be schemes
locally of finite type over `B` with maps `f i : h_{P i} → S` over `B` representable by
algebraic spaces with smooth projections. Then any algebraic space `X` over `B` with a map
`q : X → S` over `B` that represents the indexed relative 2-fibre product of the `P i` over `S`
(compatibly with the maps to `S` and the projections) is locally of finite type over `B`: its
structure map `X → h_B` is locally of finite type on some étale presentation. -/
@[blueprint "def.stack_layer.users.normal_cone.finite_product_locally_finite_type"]
theorem finiteProductLocallyFiniteType
    {I : Type*} (n : ℕ) (eI : Fin (n + 1) ≃ I) {B : Scheme.{u}}
    (S : StackOver B) (hS : IsAlgebraicStack S.X) (hSmoothS : IsSmoothOver S)
    (hLocallyFiniteTypeS : ∃ A : SmoothAtlas S.X.toSchPseudofunctor,
      LocallyOfFiniteType (S.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))))
    (P : I → Over B)
    (hLocallyFiniteTypeP : ∀ i, LocallyOfFiniteType (P i).hom)
    (f : ∀ i, StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (P i).hom))) S)
    (hSmoothRepresentable : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (f i).left)
    (X : Over (AlgSpace.ofScheme.obj B))
    (q : StackOver.Hom (StackOver.ofAlgSpace X) S)
    (hRepresentation :
      let D := indexedRelativeTwoFibreProductData n eI S.X.toSchPseudofunctor
        (fun i => (P i).left) (fun i => (f i).left)
      ∃ (e : Bicategory.Equivalence D.1 (ofAlgSpace X.left).toSchPseudofunctor),
        ∃ (baseCompat : e.hom ≫ q.left ≅ D.2.1),
          ∀ i,
            ∃ (πX : (ofAlgSpace X.left).toSchPseudofunctor ⟶
                (schemeStack (P i).left).toSchPseudofunctor)
              (cohX : πX ≫ (f i).left ≅ q.left)
              (projCompat : e.hom ≫ πX ≅ (D.2.2 i).1),
              (Bicategory.whiskerRightIso projCompat (f i).left ≪≫ (D.2.2 i).2) =
                Bicategory.associator e.hom πX (f i).left ≪≫
                  Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat) :
    HoldsViaSome @LocallyOfFiniteType X.hom.hom := by
  classical
  obtain ⟨e, baseCompat, hMaps⟩ := hRepresentation
  obtain ⟨πX, cohX, projCompat, -⟩ := hMaps (eI 0)
  -- The projection `πX : h_X ⟶ h_{P (eI 0)}` is representable by algebraic spaces with smooth
  -- projections: the projection of the iterated product, transported along the equivalence `e`.
  have hπXSm : IsRepresentableWith (HoldsViaSome @Smooth) πX := by
    have hProj := iteratedProductSmoothProjections n eI S.X hS (fun i => (P i).left)
      (fun i => (f i).left) hSmoothRepresentable (eI 0)
    have hIso : πX ≅ e.inv ≫ ((indexedRelativeTwoFibreProductData n eI S.X.toSchPseudofunctor
        (fun i => (P i).left) (fun i => (f i).left)).2.2 (eI 0) |>.1) :=
      (Bicategory.leftUnitor πX).symm ≪≫ (Bicategory.whiskerRightIso e.counit πX).symm ≪≫
        Bicategory.associator e.inv e.hom πX ≪≫ Bicategory.whiskerLeftIso e.inv projCompat
    have e' : Bicategory.Equivalence (ofAlgSpace X.left).toSchPseudofunctor
        (indexedRelativeTwoFibreProductData n eI S.X.toSchPseudofunctor (fun i => (P i).left)
          (fun i => (f i).left)).1 :=
      e.symm
    have h2 := IsRepresentableWith.comp_equivalence (Bicategory.Equivalence.symm e) hProj
    rw [show (Bicategory.Equivalence.symm e).hom.vcomp
        ((indexedRelativeTwoFibreProductData n eI S.X.toSchPseudofunctor (fun i => (P i).left)
          (fun i => (f i).left)).2.2 (eI 0) |>.1) =
      (e.inv ≫ ((indexedRelativeTwoFibreProductData n eI S.X.toSchPseudofunctor
        (fun i => (P i).left) (fun i => (f i).left)).2.2 (eI 0) |>.1)) from rfl] at h2
    exact isRepresentableWith_of_iso hIso.symm h2
  -- Hence its underlying morphism of presheaves is smooth on some étale presentation.
  obtain ⟨π, hπ⟩ : HoldsViaSome @Smooth (homOfStrongTrans πX) :=
    holdsViaSome_homOfStrongTrans _ hπXSm
  -- The structure map of `X` factors through `P (eI 0)` via the projection `πX`.
  have hEq : X.hom.hom = homOfStrongTrans πX ≫ yoneda.map (P (eI 0)).hom := by
    have unwind : ∀ {Y Z : SchemePresheaf.{u}} (g : Y ⟶ Z),
        homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom g) = g := by
      intro Y Z g
      ext c x
      rfl
    have hfb : (f (eI 0)).left ≫ S.toBase =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P (eI 0)).hom) :=
      Over.w (f (eI 0))
    have hq : q.left ≫ S.toBase =
        HodgeAtoms.Stack.ofPresheafHom X.hom.hom := Over.w q
    have hstep : (πX ≫ (f (eI 0)).left) ≫ S.toBase ≅
        πX ≫ HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (P (eI 0)).hom) :=
      Bicategory.associator πX (f (eI 0)).left S.toBase ≪≫
        Bicategory.whiskerLeftIso πX (eqToIso hfb)
    have hβ : πX ≫ HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (P (eI 0)).hom) ≅ q.left ≫ S.toBase :=
      hstep.symm ≪≫ Bicategory.whiskerRightIso cohX S.toBase
    -- pointwise: the coherence identifies the two composites in the discrete stack `h_B`
    have step2 : homOfStrongTrans
        (HodgeAtoms.Stack.ofPresheafHom X.hom.hom) =
        homOfStrongTrans πX ≫ yoneda.map (P (eI 0)).hom := by
      ext c x
      have hpts : pt (yoneda.obj B)
          (((πX ≫ HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (P (eI 0)).hom)).app (.mk c)).toFunctor.obj
            (⟨⟨x⟩⟩ : ULift.{u + 1}
              (Discrete (AlgSpace.toPresheaf.obj X.left |>.obj c)))) =
          pt (yoneda.obj B)
            (((q.left ≫ S.toBase).app (.mk c)).toFunctor.obj
              (⟨⟨x⟩⟩ : ULift.{u + 1}
                (Discrete (AlgSpace.toPresheaf.obj X.left |>.obj c)))) :=
        hom_eq (yoneda.obj B)
          ((hβ.hom.as.app (.mk c)).toNatTrans.app
            (⟨⟨x⟩⟩ : ULift.{u + 1}
              (Discrete (AlgSpace.toPresheaf.obj X.left |>.obj c))))
      have eL : (homOfStrongTrans
          (HodgeAtoms.Stack.ofPresheafHom X.hom.hom)).app c x =
          pt (yoneda.obj B)
            (((q.left ≫ S.toBase).app (.mk c)).toFunctor.obj
              (⟨⟨x⟩⟩ : ULift.{u + 1}
                (Discrete (AlgSpace.toPresheaf.obj X.left |>.obj c)))) := by
        rw [← hq]
        rfl
      have eR : pt (yoneda.obj B)
          (((πX ≫ HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (P (eI 0)).hom)).app (.mk c)).toFunctor.obj
            (⟨⟨x⟩⟩ : ULift.{u + 1}
              (Discrete (AlgSpace.toPresheaf.obj X.left |>.obj c)))) =
          (homOfStrongTrans πX).app c x ≫ (P (eI 0)).hom :=
        rfl
      exact eL.trans (hpts.symm.trans eR)
    exact (unwind X.hom.hom).symm.trans step2
  refine ⟨π, ?_⟩
  have hcomp : yoneda.preimage (π.a ≫ X.hom.hom) =
      yoneda.preimage (π.a ≫ homOfStrongTrans πX) ≫ (P (eI 0)).hom := by
    have e1 : yoneda.map (yoneda.preimage (π.a ≫ X.hom.hom)) =
        π.a ≫ homOfStrongTrans πX ≫ yoneda.map (P (eI 0)).hom := by
      rw [hEq, Functor.map_preimage]
    have e2 : yoneda.map (yoneda.preimage (π.a ≫ homOfStrongTrans πX) ≫ (P (eI 0)).hom) =
        π.a ≫ homOfStrongTrans πX ≫ yoneda.map (P (eI 0)).hom := by
      rw [Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact Functor.map_injective yoneda (e1.trans e2.symm)
  rw [hcomp]
  have hSmLft : ∀ {U V : Scheme.{u}} (g : U ⟶ V), Smooth g → LocallyOfFiniteType g := by
    intro U V g hg
    exact instLocallyOfFiniteTypeOfLocallyOfFinitePresentation g
  exact MorphismProperty.comp_mem _ _ _ (hSmLft _ hπ) (hLocallyFiniteTypeP (eI 0))

end HodgeAtoms.Stack
