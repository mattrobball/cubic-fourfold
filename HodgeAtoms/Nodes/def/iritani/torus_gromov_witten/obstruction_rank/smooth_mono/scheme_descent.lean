module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.smooth_mono.affine
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.TwistedBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

private theorem spaceMap_vcomp {A B C : AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (SpaceMap f : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace B)).vcomp
      (SpaceMap g : StackInGroupoids.Hom (ofAlgSpace B) (ofAlgSpace C)) =
    (SpaceMap (f ≫ g) : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace C)) :=
  (ofPresheafHom_comp_algSpace (A := A) (B := B) (C := C) f.hom g.hom).symm

/-- Pulling back a differential comparison map `d : r^* Ω_{Y/Z} ⟶ Ω_{X/Z}` along `a : U ⟶ X`
in a commuting chart diagram `U --ψ--> V --χ--> W` over `X --r--> Y --s--> Z`, where `V ⟶ Y`
factors through an étale map into the pullback `Y ×_Z W`, is monic whenever the chart differential
map `d_UV : ψ^* Ω_{V/W} ⟶ Ω_{U/W}` is monic. -/
theorem dmRelativeDifferential_smoothMono_of_etaleChartSquare
    {X Y Z U V W YW : AlgSpace.{u}}
    (r : X ⟶ Y) (s : Y ⟶ Z)
    (ψ : U ⟶ V) (χ : V ⟶ W)
    (a : U ⟶ X) (b : V ⟶ Y) (c : W ⟶ Z)
    (hsq1 : a ≫ r = ψ ≫ b) (hsq2 : b ≫ s = χ ≫ c)
    (pr1 : YW ⟶ Y) (pr2 : YW ⟶ W) (hPB : IsPullback pr1.hom pr2.hom s.hom c.hom)
    (b₀ : V ⟶ YW) (hb₀Et : IsEtaleSpaceHom b₀)
    (hb₀1 : b₀ ≫ pr1 = b) (hb₀2 : b₀ ≫ pr2 = χ) :
    let hX := algebraicSpace_isDeligneMumford X
    let hY := algebraicSpace_isDeligneMumford Y
    let hZ := algebraicSpace_isDeligneMumford Z
    let hU := algebraicSpace_isDeligneMumford U
    let hV := algebraicSpace_isDeligneMumford V
    let hW := algebraicSpace_isDeligneMumford W
    let rm : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Y) := SpaceMap r
    let sm : StackInGroupoids.Hom (ofAlgSpace Y) (ofAlgSpace Z) := SpaceMap s
    let rsm : StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace Z) := SpaceMap (r ≫ s)
    let ψm : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace V) := SpaceMap ψ
    let χm : StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace W) := SpaceMap χ
    let ψχm : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace W) := SpaceMap (ψ ≫ χ)
    let am : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace X) := SpaceMap a
    ∀ {d}, DmRelativeDifferentialOnSections hZ hY hZ hX sm rsm rm d →
    ∀ {dUV}, DmRelativeDifferentialOnSections hW hV hW hU χm ψχm ψm dUV →
    [Mono dUV] →
    Mono ((dmModulePullback am hX hU).map d) := by
  intro hX hY hZ hU hV hW rm sm rsm ψm χm ψχm am d hd dUV hdUV _
  have hYW := algebraicSpace_isDeligneMumford YW
  let bm : StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace Y) := SpaceMap b
  let cm : StackInGroupoids.Hom (ofAlgSpace W) (ofAlgSpace Z) := SpaceMap c
  let pr1m : StackInGroupoids.Hom (ofAlgSpace YW) (ofAlgSpace Y) := SpaceMap pr1
  let pr2m : StackInGroupoids.Hom (ofAlgSpace YW) (ofAlgSpace W) := SpaceMap pr2
  let b₀m : StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace YW) := SpaceMap b₀
  -- Step 1: Base change isomorphism `pr1^* Ω_{Y/Z} ≅ Ω_{YW/W}`.
  have hcart := algSpacePullbackIsTwoCartesian (A := YW) (B := Y) (C := W) (D := Z) hPB
  obtain ⟨eYW, heYW, -⟩ := dmRelativeDifferentialBaseChange hZ hY hW hYW sm pr2m cm pr1m hcart
  -- Step 2: Étale pullback isomorphism `b₀^* Ω_{YW/W} ≅ Ω_{V/W}`.
  have hb₀cell_eq : b₀m.vcomp pr2m = χm :=
    (spaceMap_vcomp b₀ pr2).trans (congrArg (fun m : V ⟶ W => SpaceMap m) hb₀2)
  let hb₀cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace V).toSchPseudofunctor) (G := (ofAlgSpace W).toSchPseudofunctor))
      (b₀m.vcomp pr2m)
      (χm.vcomp (Pseudofunctor.StrongTrans.id (ofAlgSpace W).toSchPseudofunctor)) :=
    @Iso.trans _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace V).toSchPseudofunctor) (G := (ofAlgSpace W).toSchPseudofunctor))
      _ _ _
      (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace V).toSchPseudofunctor) (G := (ofAlgSpace W).toSchPseudofunctor))
        _ _ hb₀cell_eq)
      (Pseudofunctor.StrongTrans.rightUnitor
        (F := (ofAlgSpace V).toSchPseudofunctor) (G := (ofAlgSpace W).toSchPseudofunctor) χm).symm
  obtain ⟨db₀, hdb₀, hdb₀Iso⟩ := dmRelativeDifferential_etale hW hYW hV
    pr2m χm b₀m ((isEtaleSpaceHom_iff b₀).1 hb₀Et) hb₀cell
  -- Step 3: Composite isomorphism `eYZ : b^* Ω_{Y/Z} ≅ Ω_{V/W}` satisfying the section equation.
  let ΩYZ := (sheafDifferentialPair (inducedEtaleRingedToposMorphism sm hZ hY).structureMap).1
  have hbcomp : bm = b₀m.vcomp pr1m :=
    ((congrArg (fun m : V ⟶ Y => SpaceMap m) hb₀1.symm).trans (spaceMap_vcomp b₀ pr1).symm)
  let eYZ_comp : (dmModulePullback (b₀m.vcomp pr1m) hY hV).obj ΩYZ ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism χm hW hV).structureMap).1 :=
    (dmModulePullbackComp b₀m pr1m hV hYW hY).symm.app ΩYZ ≪≫
      (dmModulePullback b₀m hYW hV).mapIso eYW ≪≫ @asIso _ _ _ _ db₀ hdb₀Iso
  have heYZ_comp : DmRelativeDifferentialOnSections hZ hY hW hV
      sm χm (b₀m.vcomp pr1m) eYZ_comp.hom :=
    dmRelativeDifferentialChainRule hW hW hZ hV hYW hY χm pr2m sm b₀m pr1m hdb₀ heYW
  let eYZ : (dmModulePullback bm hY hV).obj ΩYZ ≅
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism χm hW hV).structureMap).1 :=
    (dmModulePullbackCongr hY hV hbcomp).app ΩYZ ≪≫ eYZ_comp
  have heYZ : DmRelativeDifferentialOnSections hZ hY hW hV sm χm bm eYZ.hom :=
    dmRelativeDifferentialOnSections_congr hZ hY hW hV sm χm hbcomp heYZ_comp
  -- Step 4: Comparison map `eXZ : a^* Ω_{X/Z} ⟶ Ω_{U/W}`.
  have houter : a ≫ (r ≫ s) = (ψ ≫ χ) ≫ c := by
    rw [← Category.assoc, hsq1, Category.assoc, hsq2, Category.assoc]
  have hcellXZ_eq : am.vcomp rsm = ψχm.vcomp cm :=
    (spaceMap_vcomp a (r ≫ s)).trans
      ((congrArg (fun m : U ⟶ Z => SpaceMap m) houter).trans (spaceMap_vcomp (ψ ≫ χ) c).symm)
  obtain ⟨eXZ, heXZ, -⟩ := dmRelativeDifferentialOnSquare hZ hX hW hU
    rsm ψχm am cm (eqToIso hcellXZ_eq)
  -- Step 5: Paste both paths from `(a ≫ r)^* Ω_{Y/Z}` to `Ω_{U/W}` and compare via uniqueness.
  have hP1 := dmRelativeDifferentialChainRule hW hZ hZ hU hX hY ψχm rsm sm am rm heXZ hd
  have hP2 := dmRelativeDifferentialChainRule hW hW hZ hU hV hY ψχm χm sm ψm bm hdUV heYZ
  have hEq : am.vcomp rm = ψm.vcomp bm :=
    (spaceMap_vcomp a r).trans
      ((congrArg (fun m : U ⟶ Y => SpaceMap m) hsq1).trans (spaceMap_vcomp ψ b).symm)
  have hcellOuter_eq : (am.vcomp rm).vcomp sm = ψχm.vcomp cm :=
    (congrArg (fun m => m.vcomp sm) (spaceMap_vcomp a r)).trans
      ((spaceMap_vcomp (a ≫ r) s).trans
        ((congrArg (fun m : U ⟶ Z => SpaceMap m) ((Category.assoc a r s).trans houter)).trans
          (spaceMap_vcomp (ψ ≫ χ) c).symm))
  have hEqPaths := dmRelativeDifferentialOnSections_eq_of_congr hZ hY hW hU
    sm ψχm hEq cm (eqToIso hcellOuter_eq) hP1 hP2
  have hMonoRHS : Mono
      ((dmModulePullbackCongr hY hU hEq).hom.app ΩYZ ≫
        (dmModulePullbackComp ψm bm hU hV hY).inv.app ΩYZ ≫
        (dmModulePullback ψm hV hU).map eYZ.hom ≫ dUV) := by
    have _ : IsIso ((dmModulePullback ψm hV hU).map eYZ.hom) :=
      Functor.map_isIso (dmModulePullback ψm hV hU) eYZ.hom
    exact mono_comp _ _
  have hMonoLHS : Mono
      ((dmModulePullbackComp am rm hU hX hY).inv.app ΩYZ ≫
        (dmModulePullback am hX hU).map d ≫ eXZ) := by
    rw [hEqPaths]
    exact hMonoRHS
  have hMonoComp : Mono ((dmModulePullback am hX hU).map d ≫ eXZ) := by
    have h1 : (dmModulePullbackComp am rm hU hX hY).hom.app ΩYZ ≫
        ((dmModulePullbackComp am rm hU hX hY).inv.app ΩYZ ≫
          (dmModulePullback am hX hU).map d ≫ eXZ) =
        (dmModulePullback am hX hU).map d ≫ eXZ := by
      rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    rw [← h1]
    exact mono_comp _ _
  exact mono_of_mono ((dmModulePullback am hX hU).map d) eXZ

/-- Monomorphy of a morphism of sheaves of modules on the small étale site of a scheme is Zariski
open-cover local. -/
private theorem mono_of_openCover_dmModulePullback
    {U : Scheme.{u}} (V : U → U.Opens) (hcov : ∀ x : U, x ∈ V x)
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor))}
    (d : A ⟶ B)
    (hd : ∀ x : U, Mono ((dmModulePullback
      (SpaceMap (AlgSpace.ofScheme.map (V x).ι))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (V x).toScheme))).map d)) :
    Mono d := by
  let Usp := AlgSpace.ofScheme.obj U
  have hU := algebraicSpace_isDeligneMumford Usp
  let JU := etaleTopology (ofAlgSpace Usp).toSchPseudofunctor
  let ιx (x : U) := AlgSpace.ofScheme.map (V x).ι
  let ιxm (x : U) : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj (V x).toScheme))
      (ofAlgSpace Usp) := SpaceMap (ιx x)
  have hιxEt (x : U) : IsRepresentableWith (HoldsViaSome @Etale) (ιxm x) :=
    (isEtaleSpaceHom_iff (ιx x)).1
      (((schemeEtaleComparison U).2.1 (V x).toScheme (V x).ι).1 inferInstance)
  -- First record that for any `f₁ f₂ : K ⟶ A` with `f₁ ≫ d = f₂ ≫ d`, `f₁` and `f₂` agree on
  -- every object in the image of `etalePostcompFunctor` for each `V x`.
  refine ⟨fun {K} f₁ f₂ hf => ?_⟩
  have hOnOpen : ∀ (x : U)
      (W' : AlgebraicSpaceEtaleObject (ofAlgSpace (AlgSpace.ofScheme.obj (V x).toScheme)).toSchPseudofunctor),
      f₁.val.app (op ((etalePostcompFunctor (ιxm x) (hιxEt x)).obj W')) =
        f₂.val.app (op ((etalePostcompFunctor (ιxm x) (hιxEt x)).obj W')) := by
    intro x W'
    have hVx := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj (V x).toScheme)
    have hEqPB : (dmModulePullback (ιxm x) hU hVx).map f₁ =
        (dmModulePullback (ιxm x) hU hVx).map f₂ := by
      have _ := hd x
      apply (cancel_mono ((dmModulePullback (ιxm x) hU hVx).map d)).1
      rw [← Functor.map_comp, ← Functor.map_comp, hf]
    let _ := etalePostcomp_isContinuous hU hVx (ιxm x) (hιxEt x)
    obtain ⟨ePB⟩ := etaleModulePullback_iso_pushforward hU hVx (ιxm x) (hιxEt x)
    have hEqPB' : (Sheaf.modulePullback _ _
        (inducedEtaleRingedToposMorphism (ιxm x) hU hVx)).map f₁ =
        (Sheaf.modulePullback _ _
          (inducedEtaleRingedToposMorphism (ιxm x) hU hVx)).map f₂ := by
      rw [← dmModulePullback_def (ιxm x) hU hVx]
      exact hEqPB
    have hPush : (SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor (ιxm x) (hιxEt x))
        (etalePostcompRingCatIso hU hVx (ιxm x) (hιxEt x)).hom).map f₁ =
        (SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor (ιxm x) (hιxEt x))
          (etalePostcompRingCatIso hU hVx (ιxm x) (hιxEt x)).hom).map f₂ := by
      have h1 := ePB.hom.naturality f₁
      have h2 := ePB.hom.naturality f₂
      rw [hEqPB'] at h1
      exact (Iso.cancel_iso_hom_left (ePB.app K) _ _).mp (h1.symm.trans h2)
    have hApp := congrArg (fun φ => φ.val.app (op W')) hPush
    ext s
    exact ConcreteCategory.congr_hom hApp s
  -- Now prove `f₁ = f₂` on every étale object `T` of `U_et`.
  apply SheafOfModules.hom_ext
  ext T s
  cases T with | op T =>
  -- Reduce to affine étale objects of `U_et`.
  have hAffCover := affineEtale_coversByProperty (ofAlgSpace Usp).toSchPseudofunctor T
  have hSepA : ∀ {Z : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor}
      (R : Sieve Z) (hR : R ∈ JU Z) (y₁ y₂ : A.val.obj (op Z)),
      (∀ ⦃W : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor⦄ (g : W ⟶ Z),
        R g → A.val.map g.op y₁ = A.val.map g.op y₂) → y₁ = y₂ := by
    intro Z R hR y₁ y₂ hy
    have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget JU _ (forget AddCommGrpCat.{u + 1})).1 A.isSheaf)
        R hR).isSeparatedFor
    exact hsep.ext fun W g hg => hy g hg
  refine hSepA _ hAffCover _ _ fun Z g hg => ?_
  obtain ⟨T₀, u, k, hT₀, rfl⟩ := hg
  have hRed : f₁.val.app (op T₀) (K.val.map k.op s) = f₂.val.app (op T₀) (K.val.map k.op s) →
      A.val.map (u ≫ k).op (f₁.val.app (op T) s) = A.val.map (u ≫ k).op (f₂.val.app (op T) s) := by
    intro h0
    have hn1 : f₁.val.app (op Z) (K.val.map (u ≫ k).op s) =
        A.val.map (u ≫ k).op (f₁.val.app (op T) s) :=
      ConcreteCategory.congr_hom (f₁.val.naturality (u ≫ k).op) s
    have hn2 : f₂.val.app (op Z) (K.val.map (u ≫ k).op s) =
        A.val.map (u ≫ k).op (f₂.val.app (op T) s) :=
      ConcreteCategory.congr_hom (f₂.val.naturality (u ≫ k).op) s
    have hkn1 : f₁.val.app (op Z) (K.val.map u.op (K.val.map k.op s)) =
        A.val.map u.op (f₁.val.app (op T₀) (K.val.map k.op s)) :=
      ConcreteCategory.congr_hom (f₁.val.naturality u.op) (K.val.map k.op s)
    have hkn2 : f₂.val.app (op Z) (K.val.map u.op (K.val.map k.op s)) =
        A.val.map u.op (f₂.val.app (op T₀) (K.val.map k.op s)) :=
      ConcreteCategory.congr_hom (f₂.val.naturality u.op) (K.val.map k.op s)
    have hKcomp : K.val.map (u ≫ k).op s = K.val.map u.op (K.val.map k.op s) := by
      rw [op_comp, K.val.map_comp]; rfl
    exact hn1.symm.trans (by rw [hKcomp, hkn1, h0, ← hkn2, ← hKcomp, hn2])
  apply hRed
  obtain ⟨S, hS, e, heEt, ⟨eT⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject T₀ hT₀
  let _ : Etale e := heEt
  let S₀ : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor := schemeEtaleObj U e
  let eT' : T₀ ≅ S₀ := eT
  let t : K.val.obj (op S₀) := K.val.map eT'.inv.op (K.val.map k.op s)
  have hFromScheme : f₁.val.app (op S₀) t = f₂.val.app (op S₀) t →
      f₁.val.app (op T₀) (K.val.map k.op s) = f₂.val.app (op T₀) (K.val.map k.op s) := by
    intro h0
    have h1 : f₁.val.app (op T₀) (K.val.map eT'.hom.op t) =
        A.val.map eT'.hom.op (f₁.val.app (op S₀) t) :=
      ConcreteCategory.congr_hom (f₁.val.naturality eT'.hom.op) t
    have h2 : f₂.val.app (op T₀) (K.val.map eT'.hom.op t) =
        A.val.map eT'.hom.op (f₂.val.app (op S₀) t) :=
      ConcreteCategory.congr_hom (f₂.val.naturality eT'.hom.op) t
    have hKt : K.val.map eT'.hom.op t = K.val.map k.op s := by
      have hcomp : K.val.map (eT'.hom ≫ eT'.inv).op (K.val.map k.op s) =
          K.val.map eT'.hom.op (K.val.map eT'.inv.op (K.val.map k.op s)) := by
        rw [op_comp, K.val.map_comp]; rfl
      change K.val.map eT'.hom.op (K.val.map eT'.inv.op (K.val.map k.op s)) = _
      rw [← hcomp, eT'.hom_inv_id, op_id, PresheafOfModules.map_id]
      rfl
    rw [hKt] at h1 h2
    exact h1.trans ((congrArg (A.val.map eT'.hom.op) h0).trans h2.symm)
  apply hFromScheme
  -- Cover `S₀ = schemeEtaleObj U e` by the preimages `Sx = e ⁻¹ᵁ V x`.
  let Wx (x : U) : AlgebraicSpaceEtaleObject (ofAlgSpace (AlgSpace.ofScheme.obj (V x).toScheme)).toSchPseudofunctor :=
    schemeEtaleObj (V x).toScheme (e.resLE (V x) (e ⁻¹ᵁ V x) le_rfl)
  let Yx (x : U) : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor :=
    (etalePostcompFunctor (ιxm x) (hιxEt x)).obj (Wx x)
  let YxExp (x : U) : AlgebraicSpaceEtaleObject (ofAlgSpace Usp).toSchPseudofunctor :=
    ⟨(Wx x).V, (Wx x).v.vcomp (ιxm x),
      compositionRepresentableEtale (Wx x).v (ιxm x) (Wx x).isEtale (hιxEt x)⟩
  let isoYx (x : U) : Yx x ≅ YxExp x :=
    eqToIso (etalePostcompFunctor_obj (ιxm x) (hιxEt x) (Wx x))
  have hAv (x : U) : (YxExp x).v = SpaceMap (AlgSpace.ofScheme.map ((e ⁻¹ᵁ V x).ι ≫ e)) :=
    (spaceMap_vcomp (AlgSpace.ofScheme.map (e.resLE (V x) (e ⁻¹ᵁ V x) le_rfl))
      (AlgSpace.ofScheme.map (V x).ι)).trans
      (congrArg (fun m : AlgSpace.ofScheme.obj (e ⁻¹ᵁ V x).toScheme ⟶ Usp => SpaceMap m)
        ((AlgSpace.ofScheme.map_comp _ _).symm.trans
          (congrArg AlgSpace.ofScheme.map (Scheme.Hom.resLE_comp_ι e le_rfl))))
  have hBv : S₀.v = SpaceMap (AlgSpace.ofScheme.map e) := rfl
  let gxExp (x : U) : YxExp x ⟶ S₀ :=
    ((algebraicSpace_etaleSite_comparison Usp).2 (YxExp x) S₀
      (AlgSpace.ofScheme.map ((e ⁻¹ᵁ V x).ι ≫ e)) (AlgSpace.ofScheme.map e) (hAv x) hBv).2
      (AlgSpace.ofScheme.map (e ⁻¹ᵁ V x).ι) (AlgSpace.ofScheme.map_comp _ _).symm |>.choose
  have hgxExp_φ (x : U) : (gxExp x).φ = AlgSpace.ofScheme.map (e ⁻¹ᵁ V x).ι :=
    ((algebraicSpace_etaleSite_comparison Usp).2 (YxExp x) S₀
      (AlgSpace.ofScheme.map ((e ⁻¹ᵁ V x).ι ≫ e)) (AlgSpace.ofScheme.map e) (hAv x) hBv).2
      (AlgSpace.ofScheme.map (e ⁻¹ᵁ V x).ι) (AlgSpace.ofScheme.map_comp _ _).symm |>.choose_spec.1
  let gx (x : U) : Yx x ⟶ S₀ := (isoYx x).hom ≫ gxExp x
  have hCovSieve : Sieve.generate (Presieve.ofArrows Yx gx) ∈ JU S₀ := by
    refine Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩
    · rintro _ _ ⟨x⟩
      exact etaleSiteHom_isEtale (ofAlgSpace Usp) hU (gx x)
    · intro pt
      induction pt using Points.ind with
      | mk fp =>
        obtain ⟨kRing, hkField, ⟨ek⟩⟩ := fp.isSpecOfField
        let _ : Field kRing := hkField.toField
        let ptSpec : Spec kRing :=
          ⟨⊥, ⟨by simp, fun {a b} h => by simpa using mul_eq_zero.mp (by simpa using h)⟩⟩
        let s₀ : S := (ek.inv ≫ fp.x).base ptSpec
        let x : U := e.base s₀
        have hs₀ : s₀ ∈ e ⁻¹ᵁ V x := hcov x
        have hRange : Set.range fp.x.base ⊆ Set.range (e ⁻¹ᵁ V x).ι.base := by
          rintro _ ⟨q, rfl⟩
          have : (ek.hom.base q).asIdeal.IsPrime := (ek.hom.base q).isPrime
          have : ptSpec.asIdeal.IsPrime := ptSpec.isPrime
          have hq : ek.hom.base q = ptSpec :=
            PrimeSpectrum.ext
              ((Ideal.eq_bot_of_prime (ek.hom.base q).asIdeal).trans
                (Ideal.eq_bot_of_prime ptSpec.asIdeal).symm)
          have hEq : fp.x.base q = s₀ := by
            change fp.x.base q = (ek.inv ≫ fp.x).base ptSpec
            rw [← hq]
            change fp.x.base q = fp.x.base (ek.inv.base (ek.hom.base q))
            have hid : ek.inv.base (ek.hom.base q) = q := by
              change (ek.hom ≫ ek.inv).base q = q
              rw [ek.hom_inv_id]; rfl
            rw [hid]
          rw [hEq]
          exact ⟨⟨s₀, hs₀⟩, rfl⟩
        let fpLift : fp.S ⟶ (e ⁻¹ᵁ V x).toScheme :=
          IsOpenImmersion.lift (e ⁻¹ᵁ V x).ι fp.x hRange
        let zExp : Points (YxExp x).V.obj := Points.mk ⟨fp.S, fp.isSpecOfField, fpLift⟩
        have hpt_comp : ∀ {F₁ F₂ F₃ : SchemePresheaf.{u}} (u₁ : F₁ ⟶ F₂) (u₂ : F₂ ⟶ F₃)
            (q : Points F₁), Points.map (u₁ ≫ u₂) q = Points.map u₂ (Points.map u₁ q) := by
          intro F₁ F₂ F₃ u₁ u₂ q
          induction q using Points.ind with
          | mk b => simp only [Points.map_mk]; rfl
        have hinv : (isoYx x).inv.φ.hom ≫ (isoYx x).hom.φ.hom = 𝟙 (YxExp x).V.obj := by
          have h1 : ((isoYx x).inv ≫ (isoYx x).hom).φ.hom = 𝟙 (YxExp x).V.obj := by
            rw [(isoYx x).inv_hom_id]; rfl
          exact h1
        refine ⟨Yx x, gx x, ⟨x⟩, Points.map (isoYx x).inv.φ.hom zExp, ?_⟩
        have hgx_hom : (gx x).φ.hom = (isoYx x).hom.φ.hom ≫ (gxExp x).φ.hom := rfl
        rw [hgx_hom]
        erw [← hpt_comp, ← Category.assoc, hinv, Category.id_comp]
        rw [Points.map_mk]
        apply congrArg Points.mk
        refine congrArg (FieldPoint.mk fp.S fp.isSpecOfField) ?_
        change (gxExp x).φ.hom.app (op fp.S) fpLift = fp.x
        rw [hgxExp_φ x]
        exact IsOpenImmersion.lift_fac (e ⁻¹ᵁ V x).ι fp.x hRange
  refine hSepA _ hCovSieve _ _ fun Z g hg => ?_
  obtain ⟨Y', u, k, ⟨x⟩, rfl⟩ := hg
  have hn1 : f₁.val.app (op Z) (K.val.map (u ≫ gx x).op t) =
      A.val.map (u ≫ gx x).op (f₁.val.app (op S₀) t) :=
    ConcreteCategory.congr_hom (f₁.val.naturality (u ≫ gx x).op) t
  have hn2 : f₂.val.app (op Z) (K.val.map (u ≫ gx x).op t) =
      A.val.map (u ≫ gx x).op (f₂.val.app (op S₀) t) :=
    ConcreteCategory.congr_hom (f₂.val.naturality (u ≫ gx x).op) t
  have hkn1 : f₁.val.app (op Z) (K.val.map u.op (K.val.map (gx x).op t)) =
      A.val.map u.op (f₁.val.app (op (Yx x)) (K.val.map (gx x).op t)) :=
    ConcreteCategory.congr_hom (f₁.val.naturality u.op) (K.val.map (gx x).op t)
  have hkn2 : f₂.val.app (op Z) (K.val.map u.op (K.val.map (gx x).op t)) =
      A.val.map u.op (f₂.val.app (op (Yx x)) (K.val.map (gx x).op t)) :=
    ConcreteCategory.congr_hom (f₂.val.naturality u.op) (K.val.map (gx x).op t)
  have hKcomp : K.val.map (u ≫ gx x).op t = K.val.map u.op (K.val.map (gx x).op t) := by
    rw [op_comp, K.val.map_comp]; rfl
  have hEqOnYx := ConcreteCategory.congr_hom (hOnOpen x (Wx x)) (K.val.map (gx x).op t)
  exact hn1.symm.trans (by rw [hKcomp, hkn1, hEqOnYx, ← hkn2, ← hKcomp, hn2])

/-- For arbitrary schemes `U --ψ--> V --χ--> W` with `ψ` smooth, the canonical transitivity map on
small-étale relative differentials `ψ^* Ω_{V/W} ⟶ Ω_{U/W}` exists, satisfies the section equation,
and is monic. -/
theorem scheme_algSpaceEtaleDifferentials_smoothMono
    {U V W : Scheme.{u}} (ψ : U ⟶ V) (χ : V ⟶ W) [Smooth ψ] :
    let Usp := AlgSpace.ofScheme.obj U
    let Vsp := AlgSpace.ofScheme.obj V
    let Wsp := AlgSpace.ofScheme.obj W
    let ψsp := AlgSpace.ofScheme.map ψ
    let χsp := AlgSpace.ofScheme.map χ
    ∃ d, DmRelativeDifferentialOnSections
      (algebraicSpace_isDeligneMumford Wsp)
      (algebraicSpace_isDeligneMumford Vsp)
      (algebraicSpace_isDeligneMumford Wsp)
      (algebraicSpace_isDeligneMumford Usp)
      (SpaceMap χsp) (SpaceMap (ψsp ≫ χsp)) (SpaceMap ψsp) d ∧ Mono d := by
  intro Usp Vsp Wsp ψsp χsp
  have hU := algebraicSpace_isDeligneMumford Usp
  have hV := algebraicSpace_isDeligneMumford Vsp
  have hW := algebraicSpace_isDeligneMumford Wsp
  have hcell_eq : (SpaceMap ψsp).vcomp (SpaceMap χsp) = (SpaceMap (ψsp ≫ χsp)).vcomp (SpaceMap (𝟙 Wsp)) := by
    have h1 := ofPresheafHom_comp_algSpace (A := Usp) (B := Vsp) (C := Wsp) ψsp.hom χsp.hom
    have h2 := ofPresheafHom_comp_algSpace (A := Usp) (B := Wsp) (C := Wsp)
      (ψsp ≫ χsp).hom (InducedCategory.Hom.hom (𝟙 Wsp))
    rw [← h1, ← h2]
    exact congrArg ofPresheafHom (Category.comp_id (ψsp ≫ χsp).hom).symm
  let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace Usp).toSchPseudofunctor) (G := (ofAlgSpace Wsp).toSchPseudofunctor))
      ((SpaceMap ψsp).vcomp (SpaceMap χsp))
      ((SpaceMap (ψsp ≫ χsp)).vcomp (SpaceMap (𝟙 Wsp))) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace Usp).toSchPseudofunctor) (G := (ofAlgSpace Wsp).toSchPseudofunctor))
      _ _ hcell_eq
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare hW hV hW hU
    (SpaceMap χsp) (SpaceMap (ψsp ≫ χsp)) (SpaceMap ψsp) (SpaceMap (𝟙 Wsp)) cell
  refine ⟨d, hd, ?_⟩
  -- For each `x : U`, choose affine opens `Wx ⊆ W`, `Vx ⊆ χ⁻¹(Wx)`, `Ux ⊆ ψ⁻¹(Vx)` with `x ∈ Ux`.
  have hCoverData : ∀ x : U,
      ∃ (Wx : W.Opens) (Vx : V.Opens) (Ux : U.Opens),
        IsAffineOpen Wx ∧ IsAffineOpen Vx ∧ IsAffineOpen Ux ∧
        x ∈ Ux ∧ Vx ≤ χ ⁻¹ᵁ Wx ∧ Ux ≤ ψ ⁻¹ᵁ Vx := by
    intro x
    obtain ⟨_, ⟨Wx, hWx, rfl⟩, hxW, -⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (χ.base (ψ.base x))) isOpen_univ
    obtain ⟨_, ⟨Vx, hVx, rfl⟩, hxV, hVW⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open hxW (Wx.is_open'.preimage χ.base.hom.continuous)
    obtain ⟨_, ⟨Ux, hUx, rfl⟩, hxU, hUV⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open hxV (Vx.is_open'.preimage ψ.base.hom.continuous)
    exact ⟨Wx, Vx, Ux, hWx, hVx, hUx, hxU, hVW, hUV⟩
  let Wx (x : U) : W.Opens := (hCoverData x).choose
  let Vx (x : U) : V.Opens := (hCoverData x).choose_spec.choose
  let Ux (x : U) : U.Opens := (hCoverData x).choose_spec.choose_spec.choose
  have hWx (x : U) : IsAffineOpen (Wx x) := (hCoverData x).choose_spec.choose_spec.choose_spec.1
  have hVx (x : U) : IsAffineOpen (Vx x) := (hCoverData x).choose_spec.choose_spec.choose_spec.2.1
  have hUx (x : U) : IsAffineOpen (Ux x) := (hCoverData x).choose_spec.choose_spec.choose_spec.2.2.1
  have hxUx (x : U) : x ∈ Ux x := (hCoverData x).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hVW (x : U) : Vx x ≤ χ ⁻¹ᵁ Wx x := (hCoverData x).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hUV (x : U) : Ux x ≤ ψ ⁻¹ᵁ Vx x := (hCoverData x).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  refine mono_of_openCover_dmModulePullback Ux hxUx d fun x => ?_
  let _ : IsAffine (Ux x).toScheme := hUx x
  let _ : IsAffine (Vx x).toScheme := hVx x
  let _ : IsAffine (Wx x).toScheme := hWx x
  let ψx : (Ux x).toScheme ⟶ (Vx x).toScheme := ψ.resLE (Vx x) (Ux x) (hUV x)
  let χx : (Vx x).toScheme ⟶ (Wx x).toScheme := χ.resLE (Wx x) (Vx x) (hVW x)
  obtain ⟨dUV, hdUV, hMonoUV⟩ := affineScheme_algSpaceEtaleDifferentials_smoothMono ψx χx
  let Vpre : V.Opens := χ ⁻¹ᵁ Wx x
  let pr1Sch : Vpre.toScheme ⟶ V := Vpre.ι
  let pr2Sch : Vpre.toScheme ⟶ (Wx x).toScheme := χ.resLE (Wx x) Vpre le_rfl
  have hPB_sch : IsPullback pr1Sch pr2Sch χ (Wx x).ι :=
    Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_opens_ι_of_eq_preimage
      χ (Wx x) Vpre rfl pr2Sch (Scheme.Hom.resLE_comp_ι χ le_rfl)
  have hPB_alg : IsPullback (AlgSpace.ofScheme.map pr1Sch).hom (AlgSpace.ofScheme.map pr2Sch).hom
      χsp.hom (AlgSpace.ofScheme.map (Wx x).ι).hom :=
    hPB_sch.map yoneda
  let b₀Sch : (Vx x).toScheme ⟶ Vpre.toScheme := Scheme.homOfLE V (hVW x)
  have hb₀Et : IsEtaleSpaceHom (AlgSpace.ofScheme.map b₀Sch) :=
    ((schemeEtaleComparison Vpre.toScheme).2.1 (Vx x).toScheme b₀Sch).1 inferInstance
  have hb₀1 : AlgSpace.ofScheme.map b₀Sch ≫ AlgSpace.ofScheme.map pr1Sch =
      AlgSpace.ofScheme.map (Vx x).ι := by
    rw [← AlgSpace.ofScheme.map_comp]
    exact congrArg AlgSpace.ofScheme.map (Scheme.homOfLE_ι V (hVW x))
  have hb₀2 : AlgSpace.ofScheme.map b₀Sch ≫ AlgSpace.ofScheme.map pr2Sch =
      AlgSpace.ofScheme.map χx := by
    rw [← AlgSpace.ofScheme.map_comp]
    apply congrArg AlgSpace.ofScheme.map
    rw [← cancel_mono (Wx x).ι, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.homOfLE_ι]
  have hsq1 : AlgSpace.ofScheme.map (Ux x).ι ≫ ψsp =
      AlgSpace.ofScheme.map ψx ≫ AlgSpace.ofScheme.map (Vx x).ι := by
    rw [← AlgSpace.ofScheme.map_comp, ← AlgSpace.ofScheme.map_comp]
    exact congrArg AlgSpace.ofScheme.map (Scheme.Hom.resLE_comp_ι ψ (hUV x)).symm
  have hsq2 : AlgSpace.ofScheme.map (Vx x).ι ≫ χsp =
      AlgSpace.ofScheme.map χx ≫ AlgSpace.ofScheme.map (Wx x).ι := by
    rw [← AlgSpace.ofScheme.map_comp, ← AlgSpace.ofScheme.map_comp]
    exact congrArg AlgSpace.ofScheme.map (Scheme.Hom.resLE_comp_ι χ (hVW x)).symm
  exact dmRelativeDifferential_smoothMono_of_etaleChartSquare
    ψsp χsp (AlgSpace.ofScheme.map ψx) (AlgSpace.ofScheme.map χx)
    (AlgSpace.ofScheme.map (Ux x).ι) (AlgSpace.ofScheme.map (Vx x).ι) (AlgSpace.ofScheme.map (Wx x).ι)
    hsq1 hsq2 (AlgSpace.ofScheme.map pr1Sch) (AlgSpace.ofScheme.map pr2Sch) hPB_alg
    (AlgSpace.ofScheme.map b₀Sch) hb₀Et hb₀1 hb₀2 hd hdUV

end HodgeAtoms.Stack
