module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_unramified
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_affine
public import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

universe u

/-- The split torus of rank `r` over the field `k`. This is a pure renaming of
`splitTorusOver (Spec k) (ULift (Fin r))` used to keep statements readable. -/
abbrev torusOver (k : Type u) [Field k] (r : ℕ) :
    Grp (Over (Spec (CommRingCat.of k))) :=
  splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))

/-- The pullback of the rank-`r` torus over `k` along a map `g : U ⟶ Spec k`. -/
abbrev torusPullback (k : Type u) [Field k] (r : ℕ) (U : Scheme.{u})
    (g : U ⟶ Spec (CommRingCat.of k)) : Scheme.{u} :=
  pullback (torusOver k r).X.hom g

/-- Restriction of the torus pullback to the preimage of an open `W` of the base. -/
noncomputable def torusPullbackRestrictMap {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    torusPullback k r W.toScheme (W.ι ≫ g) ⟶ torusPullback k r U g :=
  pullback.lift
    (pullback.fst (torusOver k r).X.hom (W.ι ≫ g))
    (pullback.snd (torusOver k r).X.hom (W.ι ≫ g) ≫ W.ι)
    (by
      rw [pullback.condition (f := (torusOver k r).X.hom) (g := W.ι ≫ g)]
      simp only [Category.assoc])

/-- First projection of the open restriction of a torus pullback. -/
theorem torusPullbackRestrictMap_fst {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    torusPullbackRestrictMap (r := r) g W ≫ pullback.fst (torusOver k r).X.hom g =
      pullback.fst (torusOver k r).X.hom (W.ι ≫ g) :=
  pullback.lift_fst _ _ _

/-- Second projection of the open restriction of a torus pullback. -/
theorem torusPullbackRestrictMap_snd {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    torusPullbackRestrictMap (r := r) g W ≫ pullback.snd (torusOver k r).X.hom g =
      pullback.snd (torusOver k r).X.hom (W.ι ≫ g) ≫ W.ι :=
  pullback.lift_snd _ _ _

/-- The open restriction of a torus pullback is a pullback over the open base. -/
theorem torusPullbackRestrictMap_isPullback {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    IsPullback (pullback.snd (torusOver k r).X.hom (W.ι ≫ g))
      (torusPullbackRestrictMap (r := r) g W) W.ι (pullback.snd (torusOver k r).X.hom g) := by
  apply IsPullback.mk'
  · exact (torusPullbackRestrictMap_snd g W).symm
  · intro X φ φ' hφ_fst hφ_snd
    apply pullback.hom_ext
    · calc
        φ ≫ pullback.fst (torusOver k r).X.hom (W.ι ≫ g)
            = φ ≫ (torusPullbackRestrictMap (r := r) g W ≫
                pullback.fst (torusOver k r).X.hom g) := by
                  rw [torusPullbackRestrictMap_fst]
        _ = (φ ≫ torusPullbackRestrictMap (r := r) g W) ≫
              pullback.fst (torusOver k r).X.hom g :=
              (Category.assoc _ _ _).symm
        _ = (φ' ≫ torusPullbackRestrictMap (r := r) g W) ≫
              pullback.fst (torusOver k r).X.hom g := by rw [hφ_snd]
        _ = φ' ≫ (torusPullbackRestrictMap (r := r) g W ≫
              pullback.fst (torusOver k r).X.hom g) :=
              Category.assoc _ _ _
        _ = φ' ≫ pullback.fst (torusOver k r).X.hom (W.ι ≫ g) := by
              rw [torusPullbackRestrictMap_fst]
    · exact hφ_fst
  · intro X a b hab
    let l : X ⟶ torusPullback k r W.toScheme (W.ι ≫ g) :=
      pullback.lift (b ≫ pullback.fst (torusOver k r).X.hom g) a (by
        rw [Category.assoc, pullback.condition (f := (torusOver k r).X.hom) (g := g),
          ← Category.assoc, ← hab, Category.assoc])
    refine ⟨l, ?_, ?_⟩
    · dsimp only [l]
      exact pullback.lift_snd _ _ _
    · apply pullback.hom_ext
      · calc
          (l ≫ torusPullbackRestrictMap (r := r) g W) ≫
              pullback.fst (torusOver k r).X.hom g
              = l ≫ (torusPullbackRestrictMap (r := r) g W ≫
                  pullback.fst (torusOver k r).X.hom g) :=
                  Category.assoc _ _ _
          _ = l ≫ pullback.fst (torusOver k r).X.hom (W.ι ≫ g) := by
                rw [torusPullbackRestrictMap_fst]
          _ = b ≫ pullback.fst (torusOver k r).X.hom g := by
                dsimp only [l]
                exact pullback.lift_fst _ _ _
      · calc
          (l ≫ torusPullbackRestrictMap (r := r) g W) ≫
              pullback.snd (torusOver k r).X.hom g
              = l ≫ (torusPullbackRestrictMap (r := r) g W ≫
                  pullback.snd (torusOver k r).X.hom g) :=
                  Category.assoc _ _ _
          _ = l ≫ (pullback.snd (torusOver k r).X.hom (W.ι ≫ g) ≫ W.ι) := by
                rw [torusPullbackRestrictMap_snd]
          _ = (l ≫ pullback.snd (torusOver k r).X.hom (W.ι ≫ g)) ≫ W.ι :=
                (Category.assoc _ _ _).symm
          _ = a ≫ W.ι := by
                dsimp only [l]
                rw [pullback.lift_snd]
          _ = b ≫ pullback.snd (torusOver k r).X.hom g := hab

/-- The open restriction of a torus pullback is an open immersion. -/
theorem torusPullbackRestrictMap_isOpenImmersion {k : Type u} [Field k] {r : ℕ}
    {U : Scheme.{u}} (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    IsOpenImmersion (torusPullbackRestrictMap (r := r) g W) := by
  let sU := pullback.snd (torusOver k r).X.hom g
  have hsq := torusPullbackRestrictMap_isPullback (r := r) g W
  have hcomp : IsOpenImmersion
      ((hsq.isoPullback).hom ≫ pullback.snd W.ι sU) := inferInstance
  rw [hsq.isoPullback_hom_snd] at hcomp
  exact hcomp

/-- The range of the open restriction map is the preimage of the open base. -/
theorem torusPullbackRestrictMap_range {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    Set.range (torusPullbackRestrictMap (r := r) g W).base =
      (pullback.snd (torusOver k r).X.hom g).base ⁻¹' (W : Set U) := by
  let sU := pullback.snd (torusOver k r).X.hom g
  have hsq := torusPullbackRestrictMap_isPullback (r := r) g W
  have hrange_iso : Set.range ((hsq.isoPullback).hom ≫ pullback.snd W.ι sU).base =
      Set.range (pullback.snd W.ι sU).base := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, rfl⟩
      exact ⟨(hsq.isoPullback).hom.base x, rfl⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨(hsq.isoPullback).inv.base x, ?_⟩
      have hinv : (hsq.isoPullback).hom.base ((hsq.isoPullback).inv.base x) = x := by
        have h := congrArg (fun φ : pullback W.ι sU ⟶ pullback W.ι sU => φ.base x)
          hsq.isoPullback.inv_hom_id
        simpa using h
      change (pullback.snd W.ι sU).base
        ((hsq.isoPullback).hom.base ((hsq.isoPullback).inv.base x)) = _
      rw [hinv]
  have h1 : Set.range (torusPullbackRestrictMap (r := r) g W).base =
      Set.range ((hsq.isoPullback).hom ≫ pullback.snd W.ι sU).base := by
    rw [hsq.isoPullback_hom_snd]
  rw [h1, hrange_iso,
    IsOpenImmersion.range_pullbackSnd (f := W.ι) (g := sU), Scheme.Opens.opensRange_ι]
  rfl

/-- The identity section commutes with restriction of the torus pullback to an open of the
base. -/
theorem torusUnitSection_restrict {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) :
    torusUnitSection r (W.ι ≫ g) ≫ torusPullbackRestrictMap (r := r) g W =
      W.ι ≫ torusUnitSection r g := by
  let T := torusOver k r
  apply pullback.hom_ext
  · calc
      (torusUnitSection r (W.ι ≫ g) ≫ torusPullbackRestrictMap (r := r) g W) ≫
          pullback.fst T.X.hom g
          = torusUnitSection r (W.ι ≫ g) ≫
              (torusPullbackRestrictMap (r := r) g W ≫ pullback.fst T.X.hom g) :=
              Category.assoc _ _ _
      _ = torusUnitSection r (W.ι ≫ g) ≫ pullback.fst T.X.hom (W.ι ≫ g) := by
            rw [torusPullbackRestrictMap_fst]
      _ = (W.ι ≫ g) ≫ (η[T.X]).left := torusUnitSection_fst r (W.ι ≫ g)
      _ = W.ι ≫ (g ≫ (η[T.X]).left) := by rw [Category.assoc]
      _ = W.ι ≫ (torusUnitSection r g ≫ pullback.fst T.X.hom g) := by
            rw [← torusUnitSection_fst r g]
      _ = (W.ι ≫ torusUnitSection r g) ≫ pullback.fst T.X.hom g :=
            (Category.assoc _ _ _).symm
  · calc
      (torusUnitSection r (W.ι ≫ g) ≫ torusPullbackRestrictMap (r := r) g W) ≫
          pullback.snd T.X.hom g
          = torusUnitSection r (W.ι ≫ g) ≫
              (torusPullbackRestrictMap (r := r) g W ≫ pullback.snd T.X.hom g) :=
              Category.assoc _ _ _
      _ = torusUnitSection r (W.ι ≫ g) ≫
            (pullback.snd T.X.hom (W.ι ≫ g) ≫ W.ι) := by
            rw [torusPullbackRestrictMap_snd]
      _ = (torusUnitSection r (W.ι ≫ g) ≫
            pullback.snd T.X.hom (W.ι ≫ g)) ≫ W.ι :=
            (Category.assoc _ _ _).symm
      _ = 𝟙 W.toScheme ≫ W.ι := by rw [torusUnitSection_snd r (W.ι ≫ g)]
      _ = W.ι := Category.id_comp _
      _ = W.ι ≫ 𝟙 U := (Category.comp_id _).symm
      _ = W.ι ≫ (torusUnitSection r g ≫ pullback.snd T.X.hom g) := by
            rw [← torusUnitSection_snd r g]
      _ = (W.ι ≫ torusUnitSection r g) ≫ pullback.snd T.X.hom g :=
            (Category.assoc _ _ _).symm

/-- Sections of a finite formally unramified map over a torus pullback, agreeing after the
identity section, agree on the preimage of an affine open of the base. -/
theorem sections_eq_on_restrict {k : Type u} [Field k] {r : ℕ} {U : Scheme.{u}}
    (g : U ⟶ Spec (CommRingCat.of k)) (W : U.Opens) (hWaff : IsAffineOpen W)
    {I : Scheme.{u}} (f : I ⟶ torusPullback k r U g) [IsFinite f] [FormallyUnramified f]
    (s s' : torusPullback k r U g ⟶ I)
    (hs : s ≫ f = 𝟙 _) (hs' : s' ≫ f = 𝟙 _)
    (h : torusUnitSection r g ≫ s = torusUnitSection r g ≫ s') :
    torusPullbackRestrictMap (r := r) g W ≫ s = torusPullbackRestrictMap (r := r) g W ≫ s' := by
  classical
  haveI : IsAffine W.toScheme := hWaff
  let toV := torusPullbackRestrictMap (r := r) g W
  let V0 := torusPullback k r W.toScheme (W.ι ≫ g)
  let I0 := pullback f toV
  let f0 : I0 ⟶ V0 := pullback.snd f toV
  have hf0_fin : IsFinite f0 := by
    dsimp only [f0]
    infer_instance
  have hf0_unram : FormallyUnramified f0 := by
    haveI : MorphismProperty.IsStableUnderBaseChangeAlong (@FormallyUnramified) toV :=
      MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
        @FormallyUnramified toV
    dsimp only [f0]
    exact MorphismProperty.pullback_snd (P := @FormallyUnramified) f toV (by infer_instance)
  let sec (t : torusPullback k r U g ⟶ I) (ht : t ≫ f = 𝟙 _) : V0 ⟶ I0 :=
    pullback.lift (toV ≫ t) (𝟙 V0) (by
      rw [Category.assoc, ht, Category.comp_id, Category.id_comp])
  let s0 : V0 ⟶ I0 := sec s hs
  let s0' : V0 ⟶ I0 := sec s' hs'
  have hs0_f0 : s0 ≫ f0 = 𝟙 V0 := by
    dsimp only [s0, sec, f0]
    exact pullback.lift_snd _ _ _
  have hs0'_f0 : s0' ≫ f0 = 𝟙 V0 := by
    dsimp only [s0', sec, f0]
    exact pullback.lift_snd _ _ _
  have hs0_fst : s0 ≫ pullback.fst f toV = toV ≫ s := by
    dsimp only [s0, sec]
    exact pullback.lift_fst _ _ _
  have hs0'_fst : s0' ≫ pullback.fst f toV = toV ≫ s' := by
    dsimp only [s0', sec]
    exact pullback.lift_fst _ _ _
  have hu_restrict : torusUnitSection r (W.ι ≫ g) ≫ toV =
      W.ι ≫ torusUnitSection r g :=
    torusUnitSection_restrict g W
  have hu0_eq : torusUnitSection r (W.ι ≫ g) ≫ s0 =
      torusUnitSection r (W.ι ≫ g) ≫ s0' := by
    apply pullback.hom_ext
    · calc
        (torusUnitSection r (W.ι ≫ g) ≫ s0) ≫ pullback.fst f toV
            = torusUnitSection r (W.ι ≫ g) ≫
                (s0 ≫ pullback.fst f toV) := Category.assoc _ _ _
        _ = torusUnitSection r (W.ι ≫ g) ≫ (toV ≫ s) := by rw [hs0_fst]
        _ = (torusUnitSection r (W.ι ≫ g) ≫ toV) ≫ s :=
              (Category.assoc _ _ _).symm
        _ = (W.ι ≫ torusUnitSection r g) ≫ s := by rw [hu_restrict]
        _ = W.ι ≫ (torusUnitSection r g ≫ s) := Category.assoc _ _ _
        _ = W.ι ≫ (torusUnitSection r g ≫ s') := by rw [h]
        _ = (W.ι ≫ torusUnitSection r g) ≫ s' :=
              (Category.assoc _ _ _).symm
        _ = (torusUnitSection r (W.ι ≫ g) ≫ toV) ≫ s' := by rw [hu_restrict]
        _ = torusUnitSection r (W.ι ≫ g) ≫ (toV ≫ s') :=
              Category.assoc _ _ _
        _ = torusUnitSection r (W.ι ≫ g) ≫
              (s0' ≫ pullback.fst f toV) := by rw [hs0'_fst]
        _ = (torusUnitSection r (W.ι ≫ g) ≫ s0') ≫ pullback.fst f toV :=
              (Category.assoc _ _ _).symm
    · calc
        (torusUnitSection r (W.ι ≫ g) ≫ s0) ≫ pullback.snd f toV
            = torusUnitSection r (W.ι ≫ g) ≫
                (s0 ≫ pullback.snd f toV) := Category.assoc _ _ _
        _ = torusUnitSection r (W.ι ≫ g) ≫ 𝟙 V0 := by
              dsimp only [s0, sec, f0, I0, V0] at hs0_f0 ⊢
              rw [hs0_f0]
        _ = torusUnitSection r (W.ι ≫ g) := Category.comp_id _
        _ = torusUnitSection r (W.ι ≫ g) ≫ 𝟙 V0 := (Category.comp_id _).symm
        _ = torusUnitSection r (W.ι ≫ g) ≫
              (s0' ≫ pullback.snd f toV) := by
              dsimp only [s0', sec, f0, I0, V0] at hs0'_f0 ⊢
              rw [hs0'_f0]
        _ = (torusUnitSection r (W.ι ≫ g) ≫ s0') ≫ pullback.snd f toV :=
              (Category.assoc _ _ _).symm
  have hs0_eq : s0 = s0' :=
    sections_eq_of_unit_section (r := r) (U := W.toScheme) (g := W.ι ≫ g)
      (I := I0) f0 s0 s0' hs0_f0 hs0'_f0 hu0_eq
  have hfst := congrArg (fun t : V0 ⟶ I0 => t ≫ pullback.fst f toV) hs0_eq
  simpa only [hs0_fst, hs0'_fst] using hfst

/-- Two isomorphisms between the fibres of two maps to a Deligne-Mumford stack over the rank-`r`
torus pullback are equal if they agree after restriction along the identity section. -/
theorem isom_eq_of_unit_section {k : Type u} [Field k] {r : ℕ}
    {Z : StackOver (Spec (CommRingCat.of k))}
    (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (U : Scheme.{u}) (g : U ⟶ Spec (CommRingCat.of k))
    (x y : StackInGroupoids.Hom (schemeStack (torusPullback k r U g)) Z.X)
    (hS2 : Z.str ((x.app (.mk (op (torusPullback k r U g)))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 (torusPullback k r U g)))) =
      Z.str ((y.app (.mk (op (torusPullback k r U g)))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 (torusPullback k r U g)))))
    (φ ψ : (x.app ⟨op (torusPullback k r U g)⟩).toFunctor.obj
        (StacksBridge.mapObj (𝟙 (torusPullback k r U g))) ≅
      (y.app ⟨op (torusPullback k r U g)⟩).toFunctor.obj
        (StacksBridge.mapObj (𝟙 (torusPullback k r U g))))
    (h : (StacksBridge.isomPointwise x y).map (torusUnitSection r g).op
        ⟨𝟙 (torusPullback k r U g), φ⟩ =
      (StacksBridge.isomPointwise x y).map (torusUnitSection r g).op
        ⟨𝟙 (torusPullback k r U g), ψ⟩) :
    φ = ψ := by
  classical
  let V := torusPullback k r U g
  let u := torusUnitSection r g
  obtain ⟨I, f, hfin, e, he⟩ :=
    HodgeAtoms.Stack.exists_finite_isomScheme hDM hSep V x y hS2
  haveI : IsFinite f := hfin
  have hf_unram : FormallyUnramified f :=
    formallyUnramified_of_finite_isomPointwise (Z := Z) hDM V x y I f e he
  let pφ : (StacksBridge.isomPointwise x y).obj (op V) := ⟨𝟙 V, φ⟩
  let pψ : (StacksBridge.isomPointwise x y).obj (op V) := ⟨𝟙 V, ψ⟩
  let s : V ⟶ I := e.inv.app (op V) pφ
  let s' : V ⟶ I := e.inv.app (op V) pψ
  have hs_hom : e.hom.app (op V) s = pφ := by
    dsimp only [s]
    exact CategoryTheory.Iso.inv_hom_id_app_apply e (op V) pφ
  have hs'_hom : e.hom.app (op V) s' = pψ := by
    dsimp only [s']
    exact CategoryTheory.Iso.inv_hom_id_app_apply e (op V) pψ
  have hbase_φ : (StacksBridge.isomPointwiseToBase x y).app (op V) pφ = 𝟙 V := by
    have := StacksBridge.isomPointwiseToBase_app x y (op V) pφ
    simpa [pφ] using this
  have hbase_ψ : (StacksBridge.isomPointwiseToBase x y).app (op V) pψ = 𝟙 V := by
    have := StacksBridge.isomPointwiseToBase_app x y (op V) pψ
    simpa [pψ] using this
  have hs_f : s ≫ f = 𝟙 V := by
    have happ := congrArg (fun (α : yoneda.obj I ⟶ yoneda.obj V) => α.app (op V) s) he
    have hL : (StacksBridge.isomPointwiseToBase x y).app (op V)
        (e.hom.app (op V) s) = 𝟙 V := by rw [hs_hom, hbase_φ]
    have hR : (yoneda.map f).app (op V) s = s ≫ f := by
      rw [yoneda_map_app]; rfl
    have h := by simpa [NatTrans.comp_app, hL, hR] using happ
    exact h.symm
  have hs'_f : s' ≫ f = 𝟙 V := by
    have happ := congrArg (fun (α : yoneda.obj I ⟶ yoneda.obj V) => α.app (op V) s') he
    have hL : (StacksBridge.isomPointwiseToBase x y).app (op V)
        (e.hom.app (op V) s') = 𝟙 V := by rw [hs'_hom, hbase_ψ]
    have hR : (yoneda.map f).app (op V) s' = s' ≫ f := by
      rw [yoneda_map_app]; rfl
    have h := by simpa [NatTrans.comp_app, hL, hR] using happ
    exact h.symm
  have hs_unit : u ≫ s = u ≫ s' := by
    have h1 := congrArg (fun p : (StacksBridge.isomPointwise x y).obj (op U) =>
      e.inv.app (op U) p) h
    have hnatφ : e.inv.app (op U) ((StacksBridge.isomPointwise x y).map u.op pφ) =
        (yoneda.obj I).map u.op (e.inv.app (op V) pφ) :=
      e.inv.naturality_apply u.op pφ
    have hnatψ : e.inv.app (op U) ((StacksBridge.isomPointwise x y).map u.op pψ) =
        (yoneda.obj I).map u.op (e.inv.app (op V) pψ) :=
      e.inv.naturality_apply u.op pψ
    have h1' : (yoneda.obj I).map u.op s = (yoneda.obj I).map u.op s' := by
      rw [← hnatφ, ← hnatψ]
      exact h1
    simpa [s, s'] using h1'
  have hs_eq : s = s' := by
    apply Scheme.hom_ext_of_forall s s'
    intro v
    let w : U := (pullback.snd (torusOver k r).X.hom g).base v
    obtain ⟨W, hWaff, hwW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := U) (x := w) (U := ⊤) (by trivial)
    have hlocW : torusPullbackRestrictMap (r := r) g W ≫ s =
        torusPullbackRestrictMap (r := r) g W ≫ s' :=
      sections_eq_on_restrict (r := r) g W hWaff f s s' hs_f hs'_f hs_unit
    haveI : IsOpenImmersion (torusPullbackRestrictMap (r := r) g W) :=
      torusPullbackRestrictMap_isOpenImmersion g W
    let Uv : V.Opens := (torusPullbackRestrictMap (r := r) g W).opensRange
    have hvrange : v ∈ Set.range (torusPullbackRestrictMap (r := r) g W).base := by
      rw [torusPullbackRestrictMap_range]
      exact hwW
    have hvUv : v ∈ Uv := by
      rw [Scheme.Hom.mem_opensRange]
      exact hvrange
    refine ⟨Uv, hvUv, ?_⟩
    have hrangeEq : Set.range (torusPullbackRestrictMap (r := r) g W).base =
        Set.range Uv.ι.base := by
      have h1 : (Uv : Set V) = Set.range (torusPullbackRestrictMap (r := r) g W).base :=
        Scheme.Hom.coe_opensRange (torusPullbackRestrictMap (r := r) g W)
      have h2 : (Uv : Set V) = Set.range Uv.ι.base := by
        rw [← Scheme.Hom.coe_opensRange Uv.ι, Scheme.Opens.opensRange_ι]
      rw [← h1, h2]
    have hcomp : (IsOpenImmersion.isoOfRangeEq
          (torusPullbackRestrictMap (r := r) g W) Uv.ι hrangeEq).hom ≫ (Uv.ι ≫ s) =
        (IsOpenImmersion.isoOfRangeEq
          (torusPullbackRestrictMap (r := r) g W) Uv.ι hrangeEq).hom ≫ (Uv.ι ≫ s') := by
      rw [← Category.assoc, ← Category.assoc,
        IsOpenImmersion.isoOfRangeEq_hom_fac (torusPullbackRestrictMap (r := r) g W)
          Uv.ι hrangeEq,
        hlocW]
    have h2 := congrArg (fun t => (IsOpenImmersion.isoOfRangeEq
      (torusPullbackRestrictMap (r := r) g W) Uv.ι hrangeEq).inv ≫ t) hcomp
    simpa [Category.assoc] using h2
  have hp_eq : pφ = pψ := by
    have h := congrArg (fun t : V ⟶ I => e.hom.app (op V) t) hs_eq
    simpa [hs_hom, hs'_hom] using h
  have hp_eq' : (⟨𝟙 V, φ⟩ : (StacksBridge.isomPointwise x y).obj (op V)) =
      ⟨𝟙 V, ψ⟩ := by
    simpa [pφ, pψ] using hp_eq
  injection hp_eq' with hfst hsnd

end HodgeAtoms.EquivariantFixedComponentData
