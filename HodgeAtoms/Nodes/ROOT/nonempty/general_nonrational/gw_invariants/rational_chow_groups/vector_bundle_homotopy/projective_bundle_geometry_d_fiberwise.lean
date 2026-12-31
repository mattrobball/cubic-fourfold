module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section FiberwiseSameBase

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
  (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
  (iF : F'.carrier ⟶ F.carrier)
  (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)

/-- `Z ⊂ P(F)` is the locus of points whose section factors through the test bundles of `P(F')`. -/
def IsFactorLocus
    (Z : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X) : Prop :=
  ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T),
    Z.objects.prop T x ↔
      ∃ s' : T.as.unop ⟶ (projectiveBundleTestDual hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') ⟨T.as.unop, x.base⟩).obj.projectiveBundle,
        s' ≫ (projectiveBundleTestDual hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') ⟨T.as.unop, x.base⟩).obj.projectiveBundleπ =
            𝟙 T.as.unop ∧
        s' ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T.as.unop, x.base⟩ = x.fiber.down.as.1

/-- A point `x` lies in the factor locus exactly when its section factors through `P(F')`. -/
theorem isFactorLocus_iff
    (Z : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X) :
    IsFactorLocus Y hY F hF F' hF' iF hEpi Z ↔
  ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T),
    Z.objects.prop T x ↔
      ∃ s' : T.as.unop ⟶ (projectiveBundleTestDual hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') ⟨T.as.unop, x.base⟩).obj.projectiveBundle,
        s' ≫ (projectiveBundleTestDual hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF') ⟨T.as.unop, x.base⟩).obj.projectiveBundleπ =
            𝟙 T.as.unop ∧
        s' ≫ stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T.as.unop, x.base⟩ = x.fiber.down.as.1 :=
  Iff.rfl

/-- Points of `P(F)` with the same base and the same section are equal. -/
theorem stackProjectiveBundle_obj_ext {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (b : Y.X.toSchPseudofunctor.obj T)
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T)
    (hb : b = x.base)
    (s : (stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj (op ⟨T.as.unop, b⟩))
    (hs : ∀ h : b = x.base, h ▸ s = x.fiber.down.as) :
    (⟨b, ULift.up (Discrete.mk s)⟩ : (stackProjectiveBundleStack Y hY
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T) = x := by
  obtain ⟨xb, ⟨⟨xs⟩⟩⟩ := x
  subst hb
  cases hs rfl
  rfl

/-- The map `P(F') ⟶ P(F)` lands in its factor locus. -/
theorem stackProjectiveBundle_sameBase_mem
    (Z : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZ : IsFactorLocus Y hY F hF F' hF' iF hEpi Z) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).X.toSchPseudofunctor.obj T) :
    Z.objects.prop T (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left.app
      T).toFunctor.obj w) := by
  refine (congrArg (Z.objects.prop T)
    (stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj Y hY F hF F' hF' iF hEpi T w)).mpr ?_
  exact (hZ T _).2 ⟨w.fiber.down.as.1, w.fiber.down.as.2, rfl⟩

/-- Every point of the factor locus comes from `P(F')`. -/
theorem stackProjectiveBundle_sameBase_exists_obj
    (Z : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZ : IsFactorLocus Y hY F hF F' hF' iF hEpi Z) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T)
    (hx : Z.objects.prop T x) :
    ∃ w, ((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left.app
      T).toFunctor.obj w = x := by
  obtain ⟨s', hs', hfac⟩ := (hZ T x).1 hx
  refine ⟨⟨x.base, ULift.up (Discrete.mk ⟨s', hs'⟩)⟩, ?_⟩
  refine (stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj Y hY F hF F' hF' iF hEpi T _).trans ?_
  exact stackProjectiveBundle_obj_ext Y hY F hF _ x rfl _ (fun _ => Subtype.ext hfac)

/-- The map `P(F') ⟶ P(F)` is an equivalence onto its factor locus, hence a closed immersion. -/
theorem stackProjectiveBundle_sameBase_lift_of_isFactorLocus
    (Z : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZ : IsFactorLocus Y hY F hF F' hF' iF hEpi Z) :
    IsClosedImmersion (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left ∧
      ∃ eZ : StackOver.Hom (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F')
          (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
          (Z.toStackOver (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))),
        StackInGroupoids.Hom.IsFiberwiseEquiv eZ.left ∧
        eZ.left ≫ (Z.inclusionOver _).left =
          (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left := by
  let ι := stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi
  have hmem := stackProjectiveBundle_sameBase_mem Y hY F hF F' hF' iF hEpi Z hZ
  have heq : StackInGroupoids.Hom.IsFiberwiseEquiv (Z.liftOverStack ι hmem).left :=
    Z.liftOverStack_isFiberwiseEquiv ι hmem
      (fun T => stackProjectiveBundle_sameBaseMapOfDualEpi_app_full Y hY F hF F' hF' iF hEpi T
        (stackProjTestSameBaseMap_mono Y hY F F' hF hF' iF hEpi))
      (fun T => stackProjectiveBundle_sameBaseMapOfDualEpi_app_faithful Y hY F hF F' hF' iF hEpi T)
      (fun T x hx => by
        obtain ⟨w, hw⟩ :=
          stackProjectiveBundle_sameBase_exists_obj Y hY F hF F' hF' iF hEpi Z hZ T x hx
        exact ⟨w, ⟨eqToIso hw⟩⟩)
  refine ⟨?_, Z.liftOverStack ι hmem, heq, Z.liftOverStack_comp ι hmem⟩
  have hc := IsClosedImmersion.precomp_fiberwiseEquiv (Z.liftOverStack ι hmem).left heq
    (Z.inclusionOver (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))).left Z.isClosedImmersion
  exact (congrArg IsClosedImmersion (Z.liftOverStack_comp ι hmem)).mp hc

end FiberwiseSameBase

section FiberwiseBaseChange

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (V : ClosedSubstack Y.X) (hVdm : IsDeligneMumford V.toStack)

/-- The dual of the identity's pointwise map is an epimorphism. -/
theorem epi_dual_pullbackHom_id {W : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule W)
    (y : W.toSchPseudofunctor.CoGrothendieck) :
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map
      (stackFiniteLocallyFree_pullbackHom (𝟙 M.carrier) y).op).hom := by
  rw [stackFiniteLocallyFree_pullbackHom_id, op_id, CategoryTheory.Functor.map_id]
  exact inferInstanceAs (Epi (𝟙 (M.pullback y).dual.obj))

/-- The pullback of an identity to a test point is an isomorphism. -/
theorem isIso_pullbackHom_id {W : StackInGroupoids.{u}} (M : StackFiniteLocallyFreeModule W)
    (y : W.toSchPseudofunctor.CoGrothendieck) :
    IsIso (stackFiniteLocallyFree_pullbackHom (𝟙 M.carrier) y) := by
  rw [stackFiniteLocallyFree_pullbackHom_id]
  infer_instance

/-- For the identity carrier map, the map of test bundles over `V` is an isomorphism. -/
theorem stackProjTestBundleMap_id_isIso (y : (V.toStackOver Y).X.toSchPseudofunctor.CoGrothendieck) :
    IsIso (stackProjTestBundleMapOfDualEpi (V.toStackOver Y) Y hVdm hY (V.inclusionOver Y) F hF
      (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
      (𝟙 _) (epi_dual_pullbackHom_id _) y) := by
  have h := @stackProjTestMapOfCarrier_isIso _ (V.toStackOver Y) Y hVdm hY (V.inclusionOver Y) F _ hF
    (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F) _
    (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t) (𝟙 _) y
    (isIso_pullbackHom_id _ y)
  exact @stackProjTestBundleMapOfDualEpi_isIso _ (V.toStackOver Y) Y hVdm hY (V.inclusionOver Y) F _ hF
    _ _ _ _ _ y h

/-- `P(F|_V) ⟶ P(F)` hits every point over `V`. -/
theorem stackProjectiveBundle_baseChange_exists_obj (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.obj T)
    (hx : V.objects.prop T x.base) :
    ∃ w, ((stackProjectiveBundle_baseChangeMapOfDualEpi (V.toStackOver Y) Y hVdm hY
      (V.inclusionOver Y) F hF (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
      (𝟙 _) (epi_dual_pullbackHom_id _)).left.app T).toFunctor.obj w = x := by
  let v : (V.toStackOver Y).X.toSchPseudofunctor.obj T := ⟨x.base, hx⟩
  have hiso := stackProjTestBundleMap_id_isIso Y hY F hF V hVdm ⟨T.as.unop, v⟩
  let ψ := stackProjTestBundleMapOfDualEpi (V.toStackOver Y) Y hVdm hY (V.inclusionOver Y) F hF
      (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
      (𝟙 _) (epi_dual_pullbackHom_id _) ⟨T.as.unop, v⟩
  have hψ := stackProjTestBundleMapOfDualEpi_proj (V.toStackOver Y) Y hVdm hY (V.inclusionOver Y) F hF
      (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
      (𝟙 _) (epi_dual_pullbackHom_id _) ⟨T.as.unop, v⟩
  let s := x.fiber.down.as.1 ≫ @inv _ _ _ _ ψ hiso
  have hs : s ≫ ψ = x.fiber.down.as.1 :=
    (Category.assoc _ _ _).trans ((congrArg (x.fiber.down.as.1 ≫ ·)
      (@IsIso.inv_hom_id _ _ _ _ ψ hiso)).trans (Category.comp_id _))
  refine ⟨⟨v, ULift.up (Discrete.mk ⟨s, ?_⟩)⟩, ?_⟩
  · have h2 := x.fiber.down.as.2
    refine (congrArg (s ≫ ·) hψ.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hs).trans h2
  · refine (stackProjectiveBundle_baseChangeMapOfDualEpi_app_obj (V.toStackOver Y) Y hVdm hY
      (V.inclusionOver Y) F hF _ _ _ _ T _).trans ?_
    exact stackProjectiveBundle_obj_ext Y hY F hF _ x rfl _ (fun _ => Subtype.ext hs)

/-- `P(F|_V) ⟶ P(F)` lifts to an equivalence onto the inverse image of `V`. -/
theorem stackProjectiveBundle_baseChange_lift_of_iff
    (ZV : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZ : ∀ T x, ZV.objects.prop T x ↔ V.objects.prop T x.base) :
    ∃ jV : StackOver.Hom (stackProjectiveBundleStack (V.toStackOver Y) hVdm
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F))
        (stackFiniteLocallyFree_toEtale_hasRank hVdm _ ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)))
        (ZV.toStackOver (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))),
      StackInGroupoids.Hom.IsFiberwiseEquiv jV.left ∧
      jV.left ≫ (ZV.inclusionOver _).left =
        (stackProjectiveBundle_baseChangeMapOfDualEpi (V.toStackOver Y) Y hVdm hY
          (V.inclusionOver Y) F hF (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
          (𝟙 _) (epi_dual_pullbackHom_id _)).left := by
  let uP := stackProjectiveBundle_baseChangeMapOfDualEpi (V.toStackOver Y) Y hVdm hY
    (V.inclusionOver Y) F hF (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
    (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
    (𝟙 _) (epi_dual_pullbackHom_id _)
  have hmem : ∀ T w, ZV.objects.prop T ((uP.left.app T).toFunctor.obj w) := by
    intro T w
    refine (congrArg (ZV.objects.prop T)
      (stackProjectiveBundle_baseChangeMapOfDualEpi_app_obj (V.toStackOver Y) Y hVdm hY
        (V.inclusionOver Y) F hF _ _ _ _ T w)).mpr ?_
    exact (hZ T _).2 w.base.property
  have hff : ∀ T, ((V.inclusionOver Y).left.app T).toFunctor.Full :=
    fun T => inferInstanceAs ((V.objects.prop T).ι.Full)
  have hfa : ∀ T, ((V.inclusionOver Y).left.app T).toFunctor.Faithful :=
    fun T => inferInstanceAs ((V.objects.prop T).ι.Faithful)
  refine ⟨ZV.liftOverStack uP hmem, ?_, ZV.liftOverStack_comp uP hmem⟩
  refine ZV.liftOverStack_isFiberwiseEquiv uP hmem (fun T => ?_) (fun T => ?_) ?_
  · exact stackProjectiveBundle_baseChangeMapOfDualEpi_app_full _ _ _ _ _ _ _ _ _ _ _ T (hff T)
      (fun y => have := stackProjTestBundleMap_id_isIso Y hY F hF V hVdm y; IsIso.mono_of_iso _)
  · exact stackProjectiveBundle_baseChangeMapOfDualEpi_app_faithful _ _ _ _ _ _ _ _ _ _ _ T (hfa T)
  · intro T x hx
    obtain ⟨w, hw⟩ := stackProjectiveBundle_baseChange_exists_obj Y hY F hF V hVdm T x ((hZ T x).1 hx)
    exact ⟨w, ⟨eqToIso hw⟩⟩

end FiberwiseBaseChange

section FiberwiseSquare

/-- Abstract form of the last equivalence. `g : A ⟶ P'` hits every point over `V`; `ι` is an
equivalence onto `Z`; `ιV ≫ jV` covers `g ≫ ι`. Then the lift of `ιV ≫ jV` to the inverse image of
`Z` in `ZV` is an equivalence. -/
theorem closedSubstack_square_lift_isFiberwiseEquiv {B : Scheme.{u}} {A PV P' P : StackOver B}
    (Z ZV : ClosedSubstack P.X) (ι : StackOver.Hom P' P) (g : StackOver.Hom A P')
    (ιV : StackOver.Hom A PV) (jV : StackOver.Hom PV (ZV.toStackOver P))
    (hsq : (ιV.left ≫ jV.left) ≫ (ZV.inclusionOver P).left = g.left ≫ ι.left)
    (hιfull : ∀ T, (ιV.left.app T).toFunctor.Full)
    (hιfaith : ∀ T, (ιV.left.app T).toFunctor.Faithful)
    (hjV : StackInGroupoids.Hom.IsFiberwiseEquiv jV.left)
    (hmem : ∀ T w, Z.objects.prop T ((ι.left.app T).toFunctor.obj w))
    (hess : ∀ T (x : P.X.toSchPseudofunctor.obj T), Z.objects.prop T x → ZV.objects.prop T x →
      ∃ w, (ι.left.app T).toFunctor.obj ((g.left.app T).toFunctor.obj w) = x) :
    ∃ eV : StackOver.Hom A ((Z.inverseImage (ZV.inclusionOver P).left).toStackOver (ZV.toStackOver P)),
      StackInGroupoids.Hom.IsFiberwiseEquiv eV.left ∧
      eV.left ≫ ((Z.inverseImage (ZV.inclusionOver P).left).inclusionOver (ZV.toStackOver P)).left =
        ιV.left ≫ jV.left ∧
      (eV.left ≫ ((Z.inverseImage (ZV.inclusionOver P).left).inclusionOver (ZV.toStackOver P)).left) ≫
        (ZV.inclusionOver P).left = g.left ≫ ι.left := by
  let φ : StackOver.Hom A (ZV.toStackOver P) :=
    @CategoryStruct.comp _ _ A.toOver PV.toOver (ZV.toStackOver P).toOver ιV jV
  have hobj : ∀ T w, ((φ.left.app T).toFunctor.obj w).obj =
      (ι.left.app T).toFunctor.obj ((g.left.app T).toFunctor.obj w) := fun T w =>
    congrArg (fun m : StackInGroupoids.Hom A.X P.X => (m.app T).toFunctor.obj w) hsq
  have hm : ∀ T w, (Z.inverseImage (ZV.inclusionOver P).left).objects.prop T
      ((φ.left.app T).toFunctor.obj w) := by
    intro T w
    refine (ClosedSubstack.mem_inverseImage_iff _ _ T _).2 ?_
    exact (congrArg (Z.objects.prop T) (hobj T w)).mpr (hmem T _)
  have hcomp := ClosedSubstack.liftOverStack_comp (Z.inverseImage (ZV.inclusionOver P).left)
    φ hm
  refine ⟨ClosedSubstack.liftOverStack _ φ hm, ?_, hcomp, ?_⟩
  · refine ClosedSubstack.liftOverStack_isFiberwiseEquiv _ φ hm (fun T => ?_) (fun T => ?_) ?_
    · have h1 := hιfull T
      have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hjV T.as.unop
      exact @Functor.Full.comp _ _ _ _ _ _ (ιV.left.app T).toFunctor (jV.left.app T).toFunctor h1
        h2.full
    · have h1 := hιfaith T
      have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hjV T.as.unop
      exact @Functor.Faithful.comp _ _ _ _ _ _ (ιV.left.app T).toFunctor (jV.left.app T).toFunctor h1
        h2.faithful
    · intro T x hx
      obtain ⟨w, hw⟩ := hess T x.obj ((ClosedSubstack.mem_inverseImage_iff _ _ T x).1 hx) x.property
      exact ⟨w, ⟨eqToIso (ObjectProperty.FullSubcategory.ext ((hobj T w).trans hw))⟩⟩
  · exact (congrArg (· ≫ (ZV.inclusionOver P).left) hcomp).trans hsq

/-- The last equivalence: `P(F'|_V)` is the inverse image of the factor locus in `P(F)|_V`. -/
theorem stackProjectiveBundle_eV_of_isFactorLocus
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
    (iF : F'.carrier ⟶ F.carrier)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (V : ClosedSubstack Y.X) (hVdm : IsDeligneMumford V.toStack)
    (Z ZV : ClosedSubstack (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (hZ : IsFactorLocus Y hY F hF F' hF' iF hEpi Z)
    (hZV : ∀ T x, ZV.objects.prop T x ↔ V.objects.prop T x.base)
    (hEpiV : ∀ y : (V.toStackOver Y).X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom
        (stackFiniteLocallyFree_pullbackMap (V.inclusionOver Y).left iF) y).op).hom)
    (jV : StackOver.Hom (stackProjectiveBundleStack (V.toStackOver Y) hVdm
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F))
        (stackFiniteLocallyFree_toEtale_hasRank hVdm _ ρ
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)))
        (ZV.toStackOver (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))))
    (hjV : StackInGroupoids.Hom.IsFiberwiseEquiv jV.left)
    (hsq : ((stackProjectiveBundle_sameBaseMapOfDualEpi (V.toStackOver Y) hVdm
          (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
          (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F')
          (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
          (stackFiniteLocallyFree_pullbackMap (V.inclusionOver Y).left iF) hEpiV).left ≫ jV.left) ≫
        (ZV.inclusionOver _).left =
      (stackProjectiveBundle_baseChangeMapOfDualEpi (V.toStackOver Y) Y hVdm hY
        (V.inclusionOver Y) F' hF' (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F')
        (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
        (𝟙 _) (epi_dual_pullbackHom_id _)).left ≫
      (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left) :
    ∃ eV : StackOver.Hom (stackProjectiveBundleStack (V.toStackOver Y) hVdm
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F'))
        (stackFiniteLocallyFree_toEtale_hasRank hVdm _ r'
          (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)))
        ((Z.inverseImage (ZV.inclusionOver _).left).toStackOver (ZV.toStackOver _)),
      StackInGroupoids.Hom.IsFiberwiseEquiv eV.left ∧
      eV.left ≫ ((Z.inverseImage (ZV.inclusionOver _).left).inclusionOver (ZV.toStackOver _)).left =
        (stackProjectiveBundle_sameBaseMapOfDualEpi (V.toStackOver Y) hVdm
          (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F)
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
          (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F')
          (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
          (stackFiniteLocallyFree_pullbackMap (V.inclusionOver Y).left iF) hEpiV).left ≫ jV.left ∧
      (eV.left ≫ ((Z.inverseImage (ZV.inclusionOver _).left).inclusionOver (ZV.toStackOver _)).left) ≫
        (ZV.inclusionOver _).left =
      (stackProjectiveBundle_baseChangeMapOfDualEpi (V.toStackOver Y) Y hVdm hY
        (V.inclusionOver Y) F' hF' (stackFiniteLocallyFree_pullback (V.inclusionOver Y).left F')
        (fun x t => hF' ((Pseudofunctor.CoGrothendieck.map (V.inclusionOver Y).left).obj x) t)
        (𝟙 _) (epi_dual_pullbackHom_id _)).left ≫
      (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left := by
  refine closedSubstack_square_lift_isFiberwiseEquiv Z ZV
    (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi) _ _ jV hsq
    (fun T => stackProjectiveBundle_sameBaseMapOfDualEpi_app_full _ _ _ _ _ _ _ hEpiV T
      (stackProjTestSameBaseMap_mono _ _ _ _ _ _ _ hEpiV))
    (fun T => stackProjectiveBundle_sameBaseMapOfDualEpi_app_faithful _ _ _ _ _ _ _ hEpiV T) hjV
    (stackProjectiveBundle_sameBase_mem Y hY F hF F' hF' iF hEpi Z hZ) ?_
  intro T x hx hxV
  obtain ⟨x', hx'⟩ := stackProjectiveBundle_sameBase_exists_obj Y hY F hF F' hF' iF hEpi Z hZ T x hx
  have hb : V.objects.prop T x'.base := by
    refine (congrArg (V.objects.prop T) ?_).mpr ((hZV T x).1 hxV)
    exact (congrArg (fun z => z.base)
      ((stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj Y hY F hF F' hF' iF hEpi T x').symm.trans hx'))
  obtain ⟨w, hw⟩ := stackProjectiveBundle_baseChange_exists_obj Y hY F' hF' V hVdm T x' hb
  exact ⟨w, (congrArg _ hw).trans hx'⟩

end FiberwiseSquare

end HodgeAtoms.Stack
