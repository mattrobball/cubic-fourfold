module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_subterminal.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem sectionPairMap_point_mem_aux {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    {U : AlgebraicGeometry.Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) Y)
    {W0 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {ψmap : W0.V ⟶ AlgSpace.ofScheme.obj U}
    (hs2 : @Iso ((ofAlgSpace W0.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace W0.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom ψmap.hom) p)
      (Pseudofunctor.StrongTrans.vcomp W0.v φ))
    (hW0 : ∀ (T : AlgebraicGeometry.Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W0.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W0.v) t ∈ fPts ⁻¹' A)
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W0.V.obj.obj T) (t : T.unop) :
    StackPoints.ofScheme p ((ψmap.hom.app T x : T.unop ⟶ U).base t) ∈ A := by
  let g : AlgSpace.ofScheme.obj T.unop ⟶ W0.V :=
    ObjectProperty.homMk (yonedaEquiv.symm x)
  have hg_id : g.hom.app (op T.unop) (𝟙 T.unop) = x := by
    show (yonedaEquiv.symm x).app (op T.unop) (𝟙 T.unop) = x
    exact Equiv.apply_symm_apply yonedaEquiv x
  have helem : (g ≫ ψmap).hom.app (op T.unop) (𝟙 T.unop) = ψmap.hom.app T x := by
    show (g.hom ≫ ψmap.hom).app (op T.unop) (𝟙 T.unop) = ψmap.hom.app T x
    calc (g.hom ≫ ψmap.hom).app (op T.unop) (𝟙 T.unop)
        = ψmap.hom.app (op T.unop) (g.hom.app (op T.unop) (𝟙 T.unop)) :=
          NatTrans.comp_app_apply _ _ _ _
      _ = ψmap.hom.app T x := by simp only [hg_id, Opposite.op_unop]
  let mψ : T.unop ⟶ U := (ψmap.hom.app T x : T.unop ⟶ U)
  show StackPoints.ofScheme p (mψ.base t) ∈ A
  let Achart : StackInGroupoids.Hom (schemeStack T.unop) Y :=
    Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom (g ≫ ψmap).hom) p
  let Bchart : StackInGroupoids.Hom (schemeStack T.unop) Y :=
    Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
      (Pseudofunctor.StrongTrans.vcomp W0.v φ)
  let Cchart : StackInGroupoids.Hom (schemeStack T.unop) X :=
    Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) W0.v
  have h1 : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Achart t =
      StackPoints.ofScheme p (mψ.base t) := by
    have hp1 : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Achart t =
        StackPoints.ofObj
          ((Achart.app (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := rfl
    have hp2 : StackPoints.ofScheme p (mψ.base t) =
        StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp
              (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map mψ)) p).app
            (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := by
      rw [← StackPoints.ofScheme_precomp p mψ t]
      rfl
    rw [hp1, hp2]
    apply coarseGenericPoint_eq_of_iso
    exact eqToIso (congrArg
      (fun z => (p.app ⟨op T.unop⟩).toFunctor.obj (ULift.up (Discrete.mk z))) helem)
  have eA : (Achart.app (.mk (op T.unop))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩) =
      ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom ψmap.hom) p).app ⟨op T.unop⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) :=
    congrArg (fun z => (p.app ⟨op T.unop⟩).toFunctor.obj (ULift.up (Discrete.mk z))) helem
  have eB : (Bchart.app (.mk (op T.unop))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩) =
      ((Pseudofunctor.StrongTrans.vcomp W0.v φ).app ⟨op T.unop⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) :=
    congrArg (fun z => ((Pseudofunctor.StrongTrans.vcomp W0.v φ).app
      ⟨op T.unop⟩).toFunctor.obj (ULift.up (Discrete.mk z))) hg_id
  have eiso : ((Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom ψmap.hom) p).app ⟨op T.unop⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) ≅
      ((Pseudofunctor.StrongTrans.vcomp W0.v φ).app ⟨op T.unop⟩).toFunctor.obj
        (ULift.up (Discrete.mk x)) :=
    (Cat.Hom.toNatIso
      { hom := hs2.hom.as.app ⟨op T.unop⟩
        inv := hs2.inv.as.app ⟨op T.unop⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨op T.unop⟩) hs2.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨op T.unop⟩) hs2.inv_hom_id }).app
      (ULift.up (Discrete.mk x))
  have hAB : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Achart t =
      dmFiniteTypeProperStacks.pointOfScheme Y T.unop Bchart t := by
    have hAo : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Achart t =
        StackPoints.ofObj
          ((Achart.app (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := rfl
    have hBo : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Bchart t =
        StackPoints.ofObj
          ((Bchart.app (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := rfl
    rw [hAo, hBo, eA, eB]
    exact coarseGenericPoint_eq_of_iso _ _ eiso t
  have hBC : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Bchart t =
      dmFiniteTypeProperStacks.pointOfScheme Y T.unop
        (Pseudofunctor.StrongTrans.vcomp Cchart φ) t := by
    have hBo : dmFiniteTypeProperStacks.pointOfScheme Y T.unop Bchart t =
        StackPoints.ofObj
          ((Bchart.app (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := rfl
    have hDo : dmFiniteTypeProperStacks.pointOfScheme Y T.unop
          (Pseudofunctor.StrongTrans.vcomp Cchart φ) t =
        StackPoints.ofObj
          (((Pseudofunctor.StrongTrans.vcomp Cchart φ).app (.mk (op T.unop))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T.unop ⟶ T.unop)) from ⟨⟨𝟙 T.unop⟩⟩)) t := rfl
    rw [hBo, hDo]
    exact coarseGenericPoint_eq_of_iso _ _ (Iso.refl _) t
  rw [← h1, hAB, hBC, ← hfPtsEq T.unop Cchart t]
  exact hW0 T.unop g t

private theorem factorThrough_open_exists_aux {U : AlgebraicGeometry.Scheme.{u}} (O : U.Opens)
    {W0V : AlgSpace.{u}} {ψmap : W0V ⟶ AlgSpace.ofScheme.obj U}
    (hmem : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W0V.obj.obj T) (t : T.unop),
      ((ψmap.hom.app T x : T.unop ⟶ U).base t) ∈ O) :
    ∃ ψ' : W0V ⟶ AlgSpace.ofScheme.obj O.toScheme, ψ'.hom ≫ yoneda.map O.ι = ψmap.hom := by
  haveI : AlgebraicGeometry.IsOpenImmersion O.ι :=
    AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι O
  have hrange : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W0V.obj.obj T),
      Set.range ((ψmap.hom.app T x : T.unop ⟶ U).base) ⊆ Set.range ⇑O.ι := by
    intro T x y hy
    obtain ⟨t, rfl⟩ := hy
    exact ⟨⟨(ψmap.hom.app T x : T.unop ⟶ U).base t, hmem T x t⟩, rfl⟩
  let ψ'hom : W0V.obj ⟶ yoneda.obj O.toScheme :=
    { app := fun T => TypeCat.ofHom fun x =>
        AlgebraicGeometry.IsOpenImmersion.lift O.ι (ψmap.hom.app T x : T.unop ⟶ U) (hrange T x)
      naturality := by
        intro T T' u
        ext x
        have hnat : ((yoneda.obj O.toScheme).map u
            (AlgebraicGeometry.IsOpenImmersion.lift O.ι (ψmap.hom.app T x : T.unop ⟶ U) (hrange T x)) :
            T'.unop ⟶ O.toScheme) =
            AlgebraicGeometry.IsOpenImmersion.lift O.ι
              (ψmap.hom.app T' (W0V.obj.map u x) : T'.unop ⟶ U) (hrange T' _) := by
          apply AlgebraicGeometry.IsOpenImmersion.lift_uniq O.ι _ _ _
          show (u.unop ≫ AlgebraicGeometry.IsOpenImmersion.lift O.ι
              (ψmap.hom.app T x : T.unop ⟶ U) (hrange T x)) ≫ O.ι =
            (ψmap.hom.app T' (W0V.obj.map u x) : T'.unop ⟶ U)
          simp only [Category.assoc]
          rw [AlgebraicGeometry.IsOpenImmersion.lift_fac O.ι
            (ψmap.hom.app T x : T.unop ⟶ U) (hrange T x)]
          exact (NatTrans.naturality_apply ψmap.hom u x).symm
        exact hnat.symm }
  have hψ'app : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W0V.obj.obj T),
      (ConcreteCategory.hom (ψ'hom.app T)) x =
        (AlgebraicGeometry.IsOpenImmersion.lift O.ι
          (ψmap.hom.app T x : T.unop ⟶ U) (hrange T x) :
          (yoneda.obj O.toScheme).obj T) :=
    fun T x => rfl
  have hfac : ψ'hom ≫ yoneda.map O.ι = ψmap.hom := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    simp only [NatTrans.comp_app_apply, hψ'app]
    exact AlgebraicGeometry.IsOpenImmersion.lift_fac O.ι _ _
  exact ⟨ObjectProperty.homMk ψ'hom, hfac⟩

/-- Local lifting to an object over the open `A`: on a covering sieve of `W`, every domain
admits a section pair to an étale object of `Y` lying over `A`. -/
@[blueprint "inverse_image_subterminal_unique_section_child2_local_lifting"]
theorem inverseImage_denseOpenSubterminal_localLifting {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (A : Set (dmFiniteTypeProperStacks.points Y))
    (hA : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hW : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ W.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W.v) t ∈ fPts ⁻¹' A) :
    ∃ S : Sieve W, S ∈ etaleTopology X.toSchPseudofunctor W ∧
      ∀ ⦃W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (i : W' ⟶ W), S.arrows i →
        ∃ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
          Nonempty ((denseOpenSubterminal Y A).obj (op V)) ∧
          Nonempty (((sectionPairFunctor φ hY hX).obj V).obj.obj (op W')) := by
  obtain ⟨U, p, hpEt, _hpSurj, π, R, hW0et, f, _hfφ, hfcover,
    ψmap, s, hs1, _hpts⟩ :=
    sectionPairLocalCoverLifting φ hY hX W
  let W0 : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩,
      Pseudofunctor.StrongTrans.vcomp
        (show StackInGroupoids.Hom (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩)
            (ofAlgSpace W.V) from
          HodgeAtoms.Stack.ofPresheafHom (R.toBase ≫ π.a)) W.v, hW0et⟩
  have hs2 : @Iso ((ofAlgSpace W0.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace W0.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom ψmap.hom) p)
      (Pseudofunctor.StrongTrans.vcomp W0.v φ) := by
    rw [← hs1]
    exact s.2
  have hA' : @IsOpen _ (StackPoints.instTopologicalSpace Y) A := hA
  have hOopen : IsOpen ((StackPoints.ofScheme p) ⁻¹' A) :=
    (StackPoints.isOpen_iff_ofScheme.mp hA') U p
  let O : U.Opens := ⟨_, hOopen⟩
  let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    zariskiRestrictionObj Y.toSchPseudofunctor U p hpEt O
  have hVrange : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ A := by
    intro T g t
    let a : T ⟶ ((U.restrictFunctor ⋙ CategoryTheory.Over.forget U).obj O) :=
      yonedaEquiv g.hom
    have ha_id : g.hom.app (op T) (𝟙 T) = a := rfl
    have helemV : (yoneda.map O.ι).app (op T) (g.hom.app (op T) (𝟙 T)) = a ≫ O.ι :=
      congrArg (· ≫ O.ι) ha_id
    have hpoint : dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t =
        StackPoints.ofScheme p (((a ≫ O.ι).base) t) := by
      have hp1 : dmFiniteTypeProperStacks.pointOfScheme Y T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t =
          StackPoints.ofObj
            (((Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v).app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t := rfl
      have hp2 : StackPoints.ofScheme p (((a ≫ O.ι).base) t) =
          StackPoints.ofObj
            (((Pseudofunctor.StrongTrans.vcomp
                (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (a ≫ O.ι))) p).app
              (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t := by
        rw [← StackPoints.ofScheme_precomp p (a ≫ O.ι) t]
        rfl
      rw [hp1, hp2]
      apply coarseGenericPoint_eq_of_iso
      exact eqToIso (congrArg
        (fun z => (p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk z))) helemV)
    rw [hpoint]
    exact (a.base t).2
  have hW0range : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ W0.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) W0.v) t ∈ fPts ⁻¹' A :=
    denseOpenEtale_mem_of_hom (fPts ⁻¹' A) f hW
  have hmem : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W0.V.obj.obj T) (t : T.unop),
      ((ψmap.hom.app T x : T.unop ⟶ U).base t) ∈ O :=
    fun T x t => sectionPairMap_point_mem_aux φ fPts hfPtsEq A p hs2 hW0range T x t
  obtain ⟨ψ', hfac⟩ := factorThrough_open_exists_aux O hmem
  let iso' : @Iso ((ofAlgSpace W0.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace W0.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ'.hom) V.v)
      (Pseudofunctor.StrongTrans.vcomp W0.v φ) :=
    (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom ψ'.hom)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map O.ι)) p).symm ≪≫
      Bicategory.whiskerRightIso
        ((Pseudofunctor.ofPresheafMapComp ψ'.hom (yoneda.map O.ι)).symm ≪≫
          eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hfac)) p ≪≫
      hs2
  let pair0 : (sectionPairPresheaf φ V hY hX).obj (op W0) := ⟨ψ', iso'⟩
  refine ⟨Sieve.ofArrows (fun _ : Unit => W0) (fun _ => f), hfcover, ?_⟩
  intro W' i hi
  obtain ⟨_, k, _hik⟩ :=
    (Sieve.mem_ofArrows_iff (fun _ : Unit => W0) (fun _ => f) i).mp hi
  refine ⟨V, (denseOpenSubterminal_obj_iff A V).mpr hVrange, ⟨?_⟩⟩
  exact (sectionPairPresheaf φ V hY hX).map k.op pair0

end HodgeAtoms.Stack
