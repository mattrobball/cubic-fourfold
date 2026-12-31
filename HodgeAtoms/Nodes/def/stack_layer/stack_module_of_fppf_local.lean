module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».stack_layer.big_presheaf_local
import HodgeAtoms.Nodes.«def».stack_layer.module_restriction_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.vector_bundle_dual_exact
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.Fpqc

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {X : StackInGroupoids.{u}}

/-- Arrows of the total category of a stack are determined by their base map and their
composite with any arrow out of their target. -/
private lemma stackTotal_hom_ext {W Y Z : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    (a b : W ⟶ Y) (g : Y ⟶ Z) (hb : a.base = b.base) (h : a ≫ g = b ≫ g) : a = b := by
  have := X.isGroupoid W.base
  have := X.isGroupoid Y.base
  obtain ⟨ab, af⟩ := a
  obtain ⟨bb, bf⟩ := b
  obtain rfl : ab = bb := hb
  have h2 := Pseudofunctor.CoGrothendieck.Hom.congr h
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, eqToHom_refl] at h2
  have : af = bf := (cancel_mono _).1 (h2.trans (Category.comp_id _))
  rw [this]

/-- The projection from the slice of the stack site at `x` to schemes over `x.base`. -/
private abbrev stackSlicePost (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    Over x ⥤ Over x.base :=
  Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)

private instance stackSlice_full (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (stackSlicePost x).Full :=
  ⟨fun {w w'} h => by
    obtain ⟨b, hb, hc⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
      w.hom w'.hom h.left (Over.w h)
    exact ⟨Over.homMk b hc, Over.OverMorphism.ext hb⟩⟩

private instance stackSlice_faithful (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (stackSlicePost x).Faithful :=
  ⟨fun {_ w'} {a b} h => Over.OverMorphism.ext (stackTotal_hom_ext a.left b.left w'.hom
    (congrArg CommaMorphism.left h) ((Over.w a).trans (Over.w b).symm))⟩

/-- The slice of the site of a stack over an object is, by cartesian lifts, the big site of the
underlying scheme of the object. -/
private def stackSliceLift (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    Over x.base ⥤ Over x where
  obj g := Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift x.fiber g.hom)
  map {g g'} h :=
    (stackSlicePost x).preimage
      (X := Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift x.fiber g.hom))
      (Y := Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift x.fiber g'.hom)) h
  map_id g := (stackSlicePost x).map_injective
    ((Functor.map_preimage _ _).trans ((stackSlicePost x).map_id
      (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift x.fiber g.hom))).symm)
  map_comp h k := (stackSlicePost x).map_injective (by
    refine (Functor.map_preimage _ _).trans (Eq.symm ?_)
    refine ((stackSlicePost x).map_comp _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (Functor.map_preimage _ _) (Functor.map_preimage _ _))

private lemma stackSliceLift_map_base (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    {g g' : Over x.base} (h : g ⟶ g') :
    ((stackSliceLift x).map h).left.base = h.left :=
  congrArg CommaMorphism.left
    ((stackSlicePost x).map_preimage
      (X := (stackSliceLift x).obj g) (Y := (stackSliceLift x).obj g') h)

private def stackSliceLiftCompPost (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    𝟭 (Over x.base) ≅
      stackSliceLift x ⋙ stackSlicePost x :=
  NatIso.ofComponents (fun g => Iso.refl g) (fun {g g'} h =>
    (Category.comp_id _).trans ((Eq.symm ((stackSlicePost x).map_preimage
        (X := (stackSliceLift x).obj g) (Y := (stackSliceLift x).obj g') h)).trans
      (Category.id_comp _).symm))

private def stackSliceLiftMapApp {x y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    (f : y ⟶ x) (g : Over y.base) :
    (stackSliceLift y ⋙ Over.map f).obj g ≅ (Over.map f.base ⋙ stackSliceLift x).obj g :=
  (stackSlicePost x).preimageIso (Iso.refl (Over.mk (g.hom ≫ f.base)))

private lemma stackSliceLiftMapApp_base {x y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    (f : y ⟶ x) (g : Over y.base) :
    (stackSliceLiftMapApp f g).hom.left.base = 𝟙 g.left ∧
      (stackSliceLiftMapApp f g).inv.left.base = 𝟙 g.left :=
  ⟨congrArg CommaMorphism.left ((stackSlicePost x).map_preimage
      (X := (stackSliceLift y ⋙ Over.map f).obj g)
      (Y := (Over.map f.base ⋙ stackSliceLift x).obj g)
      (Iso.refl (Over.mk (g.hom ≫ f.base))).hom),
    congrArg CommaMorphism.left ((stackSlicePost x).map_preimage
      (X := (Over.map f.base ⋙ stackSliceLift x).obj g)
      (Y := (stackSliceLift y ⋙ Over.map f).obj g)
      (Iso.refl (Over.mk (g.hom ≫ f.base))).inv)⟩

/-- Cartesian lifts commute with base change along an arrow of the total category. -/
private def stackSliceLiftMapIso {x y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    (f : y ⟶ x) : stackSliceLift y ⋙ Over.map f ≅ Over.map f.base ⋙ stackSliceLift x :=
  NatIso.ofComponents (stackSliceLiftMapApp f) (fun {g g'} h => by
    apply (stackSlicePost x).map_injective
    apply Over.OverMorphism.ext
    change ((stackSliceLift y).map h).left.base ≫ (stackSliceLiftMapApp f g').hom.left.base =
      (stackSliceLiftMapApp f g).hom.left.base ≫
        ((stackSliceLift x).map ((Over.map f.base).map h)).left.base
    rw [(stackSliceLiftMapApp_base f g').1, (stackSliceLiftMapApp_base f g).1,
      stackSliceLift_map_base, stackSliceLift_map_base]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private def stackSlicePostCompLiftApp (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (w : Over x) : (stackSlicePost x ⋙ stackSliceLift x).obj w ≅ w :=
  (stackSlicePost x).preimageIso (Iso.refl (Over.mk w.hom.base))

private lemma stackSlicePostCompLiftApp_base
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (w : Over x) :
    (stackSlicePostCompLiftApp x w).hom.left.base = 𝟙 w.left.base ∧
      (stackSlicePostCompLiftApp x w).inv.left.base = 𝟙 w.left.base :=
  ⟨congrArg CommaMorphism.left ((stackSlicePost x).map_preimage
    (X := (stackSlicePost x ⋙ stackSliceLift x).obj w) (Y := w)
    (Iso.refl (Over.mk w.hom.base)).hom),
    congrArg CommaMorphism.left ((stackSlicePost x).map_preimage
    (X := w) (Y := (stackSlicePost x ⋙ stackSliceLift x).obj w)
    (Iso.refl (Over.mk w.hom.base)).inv)⟩

private def stackSlicePostCompLift (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    stackSlicePost x ⋙ stackSliceLift x ≅ 𝟭 (Over x) :=
  NatIso.ofComponents (stackSlicePostCompLiftApp x) (fun {w w'} h => by
    apply (stackSlicePost x).map_injective
    apply Over.OverMorphism.ext
    change ((stackSliceLift x).map ((stackSlicePost x).map h)).left.base ≫
        (stackSlicePostCompLiftApp x w').hom.left.base =
      (stackSlicePostCompLiftApp x w).hom.left.base ≫ h.left.base
    rw [(stackSlicePostCompLiftApp_base x w').1, (stackSlicePostCompLiftApp_base x w).1,
      stackSliceLift_map_base]
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

private instance stackSliceLift_faithful
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) : (stackSliceLift x).Faithful :=
  Functor.Faithful.of_comp_iso (stackSliceLiftCompPost x).symm

private instance stackSliceLift_full
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) : (stackSliceLift x).Full :=
  Functor.Full.of_comp_faithful_iso (stackSliceLiftCompPost x).symm

private lemma stackSliceLift_isContinuous
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (stackSliceLift x).IsContinuous (Scheme.fppfTopology.over x.base)
      (((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
        Scheme.fppfTopology).over x) := by
  refine Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ (stackSliceLift x) (fun {_ d} _ =>
      ⟨(stackSlicePost x).obj d,
        (stackSlicePostCompLift x).app d⟩)) ⟨fun {U S} hS => ?_⟩
  rw [GrothendieckTopology.mem_over_iff] at hS ⊢
  rw [← Sieve.generate_sieve (Sieve.overEquiv _ (S.functorPushforward (stackSliceLift x)))]
  apply Precoverage.generate_mem_toGrothendieck
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    Sieve.generate_map_eq_functorPushforward]
  refine Scheme.fppfTopology.superset_covering ?_ hS
  intro V (g : V ⟶ U.left) hg
  have hg' := (Sieve.overEquiv_iff S g).1 hg
  let k : Over.mk (g ≫ U.hom) ⟶ U := Over.homMk g
  refine ⟨((stackSliceLift x).obj (Over.mk (g ≫ U.hom))).left, ((stackSliceLift x).map k).left,
    𝟙 _, ?_, ?_⟩
  · refine ⟨_, 𝟙 _, _, ?_, Category.id_comp _⟩
    rw [Sieve.overEquiv_iff]
    have h1 : (S.functorPushforward (stackSliceLift x)).arrows ((stackSliceLift x).map k) :=
      Sieve.image_mem_functorPushforward _ _ hg'
    let h : Over.mk (((stackSliceLift x).map k).left ≫ ((stackSliceLift x).obj U).hom) ⟶
        (stackSliceLift x).obj (Over.mk (g ≫ U.hom)) :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w ((stackSliceLift x).map k)).symm)
    have h2 := (S.functorPushforward (stackSliceLift x)).downward_closed h1 h
    have e : h ≫ (stackSliceLift x).map k =
        Over.homMk (U := Over.mk (((stackSliceLift x).map k).left ≫
          ((stackSliceLift x).obj U).hom)) (V := (stackSliceLift x).obj U)
          ((stackSliceLift x).map k).left rfl :=
      Over.OverMorphism.ext (Category.id_comp _)
    rwa [e] at h2
  · exact ((Category.id_comp _).trans (stackSliceLift_map_base x k)).symm

private abbrev stackRing (X : StackInGroupoids.{u}) :=
  TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)

/-- The identification of the structure ring of the big site of `x.base` with that of the
slice of the stack site over `x`. -/
private def stackSliceRingHom (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    x.base.bigRingCatSheaf.obj ⟶ (stackSliceLift x ⋙ Over.forget x).op ⋙ (stackRing X).obj where
  app V := 𝟙 _
  naturality _ _ h := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    ext r
    change (Scheme.Hom.appTop h.unop.left).hom r =
      (Scheme.Hom.appTop ((stackSliceLift x).map h.unop).left.base).hom r
    rw [stackSliceLift_map_base]
    rfl

/-- The module on the big site of `x.base` given by a module on the site of the stack. -/
private def stackSliceModule (M : SheafOfModules.{u} (stackRing X))
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    PresheafOfModules.{u} x.base.bigRingCatSheaf.obj :=
  (PresheafOfModules.pushforward (stackSliceRingHom x)).obj M.val

private lemma stackSliceModule_isSheaf (M : SheafOfModules.{u} (stackRing X))
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over x.base) (stackSliceModule M x).presheaf := by
  have := stackSliceLift_isContinuous x
  have := Functor.isContinuous_comp (stackSliceLift x) (Over.forget x)
    (Scheme.fppfTopology.over x.base)
    (((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology).over x)
    ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology)
  exact Functor.op_comp_isSheaf (stackSliceLift x ⋙ Over.forget x) _
    ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) ⟨M.val.presheaf, M.isSheaf⟩

private lemma appTop_eq_of_base_eq_id {T : Scheme.{u}} (k : T ⟶ T) (h : k = 𝟙 T) (r : Γ(T, ⊤)) :
    (Scheme.Hom.appTop k).hom r = r := by
  subst h
  rw [Scheme.Hom.id_appTop]
  rfl

private def stackSliceLiftForgetIso {x y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    (f : y ⟶ x) :
    stackSliceLift y ⋙ Over.forget y ≅ Over.map f.base ⋙ (stackSliceLift x ⋙ Over.forget x) :=
  NatIso.ofComponents (fun g => (Over.forget x).mapIso ((stackSliceLiftMapIso f).app g))
    (fun h => congrArg CommaMorphism.left ((stackSliceLiftMapIso f).hom.naturality h))

/-- The modules on the big sites of the test schemes commute with base change. -/
private def stackSliceModuleBaseChange (M : SheafOfModules.{u} (stackRing X))
    {x y : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : y ⟶ x) :
    (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback f.base).hom).obj
        (stackSliceModule M x) ≅ stackSliceModule M y :=
  modulePushforwardCompIso
    (stackSliceLiftForgetIso f)
    (stackSliceRingHom x) (Scheme.bigRingCatSheafPullback f.base).hom (stackSliceRingHom y)
    (fun W r => by
      rw [Scheme.bigRingCatSheafPullback_hom_app]
      exact appTop_eq_of_base_eq_id _ (stackSliceLiftMapApp_base f W.unop).1 r)
    (fun W r => by
      rw [Scheme.bigRingCatSheafPullback_hom_app]
      exact appTop_eq_of_base_eq_id _ (stackSliceLiftMapApp_base f W.unop).2 r) M.val

private def stackSlicePostRingHom (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (Over.forget x).op ⋙ (stackRing X).obj ⟶
      (stackSlicePost x).op ⋙
        x.base.bigRingCatSheaf.obj where
  app V := 𝟙 _
  naturality _ _ _ := rfl

/-- `stackSliceRingHom` read as a map along the lift followed by the slice projection. -/
private def stackSliceLiftRingHom (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    x.base.bigRingCatSheaf.obj ⟶
      (stackSliceLift x).op ⋙ ((Over.forget x).op ⋙ (stackRing X).obj) :=
  stackSliceRingHom x

/-- The module of `M` on the big site of `x.base` is the restriction of the restriction of
`M` to the slice at `x`. -/
private def stackSliceModuleIso (M : SheafOfModules.{u} (stackRing X))
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    (PresheafOfModules.pushforward (F := stackSliceLift x) (stackSliceLiftRingHom x)).obj
        ((PresheafOfModules.pushforward (F := Over.forget x)
          (𝟙 ((Over.forget x).op ⋙ (stackRing X).obj))).obj M.val) ≅
      stackSliceModule M x :=
  modulePushforwardCompIso (Iso.refl (stackSliceLift x ⋙ Over.forget x))
    (𝟙 ((Over.forget x).op ⋙ (stackRing X).obj)) (stackSliceLiftRingHom x) (stackSliceRingHom x)
    (fun _ _ => appTop_eq_of_base_eq_id _ rfl _) (fun _ _ => appTop_eq_of_base_eq_id _ rfl _)
    M.val

private def stackSliceLiftPostIso (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (N : PresheafOfModules.{u} x.base.bigRingCatSheaf.obj) :
    (PresheafOfModules.pushforward (F := stackSliceLift x) (stackSliceLiftRingHom x)).obj
        ((PresheafOfModules.pushforward (F := stackSlicePost x) (stackSlicePostRingHom x)).obj N) ≅
      N :=
  modulePushforwardCompIso (stackSliceLiftCompPost x) (stackSlicePostRingHom x)
      (stackSliceLiftRingHom x) (𝟙 x.base.bigRingCatSheaf.obj)
      (fun _ _ => appTop_eq_of_base_eq_id _ rfl _) (fun _ _ => appTop_eq_of_base_eq_id _ rfl _)
      N ≪≫
    modulePushforwardIdIso x.base.bigRingCatSheaf.obj N

/-- A chart of `M` over the slice at `x` gives a chart on the big site of `x.base`. -/
private def stackSliceChart (M : SheafOfModules.{u} (stackRing X))
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (N : PresheafOfModules.{u} x.base.bigRingCatSheaf.obj)
    (e : (PresheafOfModules.pushforward (F := Over.forget x)
          (𝟙 ((Over.forget x).op ⋙ (stackRing X).obj))).obj M.val ≅
        (PresheafOfModules.pushforward (F := stackSlicePost x) (stackSlicePostRingHom x)).obj N) :
    stackSliceModule M x ≅ N := by
  refine (stackSliceModuleIso M x).symm ≪≫ ?_
  refine
    (PresheafOfModules.pushforward (F := stackSliceLift x) (stackSliceLiftRingHom x)).mapIso e ≪≫
      ?_
  exact stackSliceLiftPostIso x N

private def stackSliceForgetIso (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    Over.forget x ≅ stackSlicePost x ⋙ (stackSliceLift x ⋙ Over.forget x) :=
  NatIso.ofComponents (fun w => (Over.forget x).mapIso (stackSlicePostCompLiftApp x w).symm)
    (fun h => congrArg CommaMorphism.left ((stackSlicePostCompLift x).inv.naturality h))

/-- A chart of `M` on the big site of `x.base` gives a chart over the slice at `x`. -/
private def stackSliceChartInv (M : SheafOfModules.{u} (stackRing X))
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (N : PresheafOfModules.{u} x.base.bigRingCatSheaf.obj) (e : stackSliceModule M x ≅ N) :
    (PresheafOfModules.pushforward (F := Over.forget x)
        (𝟙 ((Over.forget x).op ⋙ (stackRing X).obj))).obj M.val ≅
      (PresheafOfModules.pushforward (F := stackSlicePost x) (stackSlicePostRingHom x)).obj N :=
  (modulePushforwardCompIso (stackSliceForgetIso x) (stackSliceRingHom x)
      (stackSlicePostRingHom x) (𝟙 ((Over.forget x).op ⋙ (stackRing X).obj))
      (fun W _ => appTop_eq_of_base_eq_id _ (stackSlicePostCompLiftApp_base x W.unop).2 _)
      (fun W _ => appTop_eq_of_base_eq_id _ (stackSlicePostCompLiftApp_base x W.unop).1 _)
      M.val).symm ≪≫
    (PresheafOfModules.pushforward (F := stackSlicePost x) (stackSlicePostRingHom x)).mapIso e

/-- A module on the stack site which on the test scheme of `x` is fppf locally a finite locally
free module of rank `r` is such a module on `x`. -/
private lemma exists_stackSlice_pullback (M : SheafOfModules.{u} (stackRing X)) (r : ℕ)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (ι : Type u)
    (y : ι → Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) (f : ∀ i, y i ⟶ x)
    (L : ∀ i, FiniteLocallyFreeSheaf (y i).base)
    (hf : Presieve.ofArrows (fun i => (y i).base) (fun i => (f i).base) ∈
      Scheme.fppfPrecoverage x.base)
    (hr : ∀ i (t : (y i).base), (L i).rank t = r)
    (e : ∀ i, (PresheafOfModules.pushforward₀ (Over.forget (y i)) _).obj M.val ≅
      (PresheafOfModules.pushforward₀
        (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := y i)) _).obj
          (L i).obj.bigPresheaf) :
    ∃ P : FiniteLocallyFreeSheaf x.base, (∀ t, P.rank t = r) ∧
      Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) _).obj M.val ≅
        (PresheafOfModules.pushforward₀
          (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)) _).obj
            P.obj.bigPresheaf) := by
  have hqc : ∀ i, (L i).obj.IsQuasicoherent := fun i => by
    have := (L i).property.2
    infer_instance
  let 𝒰 : PreZeroHypercover.{u} x.base := ⟨ι, fun i => (y i).base, fun i => (f i).base⟩
  have h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage x.base :=
    Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hf
  have h𝒰J : Sieve.generate 𝒰.presieve₀ ∈ Scheme.fppfTopology x.base :=
    Precoverage.generate_mem_toGrothendieck hf
  obtain ⟨N, hq, ⟨eN⟩, eL⟩ := exists_bigPresheaf_iso_of_cover (stackSliceModule M x)
    Scheme.fppfTopology (stackSliceModule_isSheaf M x) Scheme.fppfTopology_le_fpqcTopology 𝒰 h𝒰 h𝒰J
    (fun i => (L i).obj)
    (fun i => stackSliceModuleBaseChange M (f i) ≪≫ stackSliceChart M (y i) _
      ((modulePushforwardZeroIso _ _ _).symm ≪≫ e i))
  have := hq
  let 𝒱 : x.base.Cover Scheme.fpqcPrecoverage := ⟨𝒰, h𝒰⟩
  have hlocal : ∀ i, Scheme.Modules.isFiniteLocallyFree (y i).base
      ((Scheme.Modules.pullback (f i).base).obj N) := fun i =>
    ObjectProperty.prop_of_iso _ (eL i).some.symm (L i).property
  have hfl : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N :=
    Stacks.AlgebraicGeometry.isFiniteLocallyFree_of_pullback_fpqcCover N 𝒱 fun i =>
      (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff _).mp
        (SmoothAmbientConeGeometry.isFiniteLocallyFree_stacks_of_tauCeti (hlocal i))
  obtain ⟨q, hq₁, hq₂⟩ := hfl.exists_isFiniteLocallyFreeData
  let P : FiniteLocallyFreeSheaf x.base :=
    ⟨N, (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (R := x.base.sheaf) N).2 ⟨q, hq₁, hq₂⟩⟩
  refine ⟨P, fun t => ?_, ⟨?_⟩⟩
  · let 𝒱₀ : x.base.Cover (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) :=
      ⟨𝒰, hf⟩
    obtain ⟨i, s, rfl⟩ := 𝒱₀.exists_eq t
    refine (FiniteLocallyFreeSheaf.rank_pullback_apply (f i).base P s).symm.trans ?_
    have hiso : ((FiniteLocallyFreeSheaf.pullback (f i).base).obj P).obj ≅ (L i).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ (eL i).some
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso hiso]
    exact hr i s
  · exact modulePushforwardZeroIso _ _ _ ≪≫ stackSliceChartInv M x _ eN

/-- **A module on the site of a stack which is fppf locally a rank-`r` bundle on every test
scheme is a finite locally free module of rank `r` on the stack.** -/
@[blueprint "stack_finite_locally_free_of_fppf_local"]
theorem exists_stackFiniteLocallyFree_of_fppf_local (r : ℕ)
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)))
    (h : ∀ x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor,
      ∃ (ι : Type u) (y : ι → Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
        (f : ∀ i, y i ⟶ x) (L : ∀ i, FiniteLocallyFreeSheaf (y i).base),
        Presieve.ofArrows (fun i => (y i).base) (fun i => (f i).base) ∈
            Scheme.fppfPrecoverage x.base ∧
          (∀ i (t : (y i).base), (L i).rank t = r) ∧
          ∀ i, Nonempty ((PresheafOfModules.pushforward₀ (Over.forget (y i)) _).obj M.val ≅
            (PresheafOfModules.pushforward₀ (Over.post
              (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := y i)) _).obj
                (L i).obj.bigPresheaf)) :
    ∃ E : StackFiniteLocallyFreeModule X, E.carrier = M ∧
      ∀ x t, (E.pullback x).rank t = r := by
  have key : ∀ x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor,
      ∃ P : FiniteLocallyFreeSheaf x.base, (∀ t, P.rank t = r) ∧
        Nonempty ((PresheafOfModules.pushforward₀ (Over.forget x) _).obj M.val ≅
          (PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)) _).obj
              P.obj.bigPresheaf) := fun x => by
    obtain ⟨ι, y, f, L, hf, hr, e⟩ := h x
    exact exists_stackSlice_pullback M r x ι y f L hf hr (fun i => (e i).some)
  choose P hr e using key
  exact ⟨⟨M, P, fun x => (e x).some⟩, rfl, hr⟩

end HodgeAtoms.Stack
