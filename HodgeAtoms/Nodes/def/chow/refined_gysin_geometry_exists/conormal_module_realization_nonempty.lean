module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization_finite_type
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.fibre_products
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_object_site_locally_small
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.structure_ring_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationRestrictionOfCover
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerFree
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ProjectiveSections
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_realization_ring_equiv
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_realization_rank_count

/-!
# Rank of the étale realization over a nonempty chart

Over a nonempty chart of the scheme-chart étale site, a nonempty trivializing open of the
pullback conormal sheaf yields a comparison of the chart ring with the sections of a free
module; the strong rank condition for the nontrivial ring of global functions then forces
the index type of any locally trivial generating family to be equivalent to `Fin d`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Over a nonempty chart, the generating sections of the restriction of the étale
realization whose evaluation morphism is an isomorphism have index type equivalent to
`Fin d`. -/
theorem etaleModuleRealization_over_nonempty_generatingSections_rank
    (X : AlgSpace.{u}) {Z P : Scheme.{u}} (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (j : Z ⟶ P) [AlgebraicGeometry.IsClosedImmersion j] {d : ℕ}
    (hreg : j.IsRegularImmersion d)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hT : ¬ IsEmpty ↥T.U)
    (σ : ((etaleModuleRealization X Z g j.conormal.obj
        (HodgeAtoms.conormalSheaf_isQuasicoherent j)).over T).GeneratingSections)
    [Finite σ.I] [IsIso σ.π] :
    Nonempty (σ.I ≃ Fin d) := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let Sitec := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let Jc := schemeObjectSite S
  let N := j.conormal.obj
  let hNqc := HodgeAtoms.conormalSheaf_isQuasicoherent j
  let gT := HodgeAtoms.Stack.ofPresheafHom g.hom
  let E := etaleModuleRealization X Z g N hNqc
  haveI : HasPullbacks Sitec := schemeObjectSite_hasPullbacks X
  let Pr : Sitecᵒᵖ ⥤ CommRingCat.{u + 1} := chartRealizationStructureRingPresheaf S
  let P₀ : Sitecᵒᵖ ⥤ RingCat.{u + 1} := Pr ⋙ forget₂ CommRingCat RingCat
  have hP₀sheaf : Presheaf.IsSheaf Jc P₀ := chartRealizationStructureRingPresheaf_isSheaf X
  let Rsh : Sheaf Jc RingCat.{u + 1} := ⟨P₀, hP₀sheaf⟩
  let βEquiv : ∀ (A : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      P₀.obj (Opposite.op A) ≃+* Γ(A.U, ⊤) :=
    fun A => chartRealizationStructureRingPresheaf_equiv_globalSections X A
  haveI : Fintype σ.I := Fintype.ofFinite _
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hT
  let z := schemeChartToBase T gT z₀
  obtain ⟨V, u, hu, hzV, ⟨eV⟩⟩ := hreg.exists_pullback_conormal_iso_free z
  haveI : IsOpenImmersion u := hu
  have hz₀V : z₀ ∈ schemeChartToBase T gT ⁻¹ᵁ ⟨Set.range ⇑u, hu.isOpen_range⟩ := hzV
  let WV : T.U.Opens := schemeChartToBase T gT ⁻¹ᵁ ⟨Set.range ⇑u, hu.isOpen_range⟩
  let f : WV.toScheme ⟶ T.U := WV.ι
  have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
    intro A B e
    refine isEtaleSpaceHom_of_isPullback e.hom (fun T' t => ?_)
    refine ⟨yoneda.obj T', IsAlgebraicSpace.yoneda_obj T', t ≫ e.inv.hom,
      yoneda.map (𝟙 T'), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T')).2
        (inferInstance : Etale (𝟙 T'))
  have hrepT : IsRepresentableWith (HoldsViaSome @Etale) T.toX := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom T.chart.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (hiso T.chart.symm)
    exact compositionRepresentableEtale _ _ h1 T.object.isEtale
  let objW : AlgebraicSpaceEtaleObject S :=
    { V := AlgSpace.ofScheme.obj WV.toScheme
      v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp T.toX
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).mp
          ((schemeYoneda_morphism_isEtale_iff T.U WV.toScheme f).1
            (inferInstance : Etale f)))
        hrepT }
  let W : Sitec := ⟨objW, WV.toScheme, Iso.refl _⟩
  let a : W ⟶ T := InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map f ≫ T.chart.inv)
      (fun _ _ => Iso.refl _) (by intros T' T'' u' x; exact Subsingleton.elim _ _))
  have hbase : schemeChartToBase W gT = f ≫ schemeChartToBase T gT := by
    have hmap : yoneda.map (schemeChartToBase W gT) =
        yoneda.map (f ≫ schemeChartToBase T gT) := by
      simp only [schemeChartToBase, Functor.map_preimage, yoneda.map_comp]
      ext c x
      rfl
    exact yoneda.map_injective hmap
  let w := schemeChartToBase W gT
  -- the image of the chart factors through the trivializing open `V`
  have hwsub : Set.range ⇑w ⊆ Set.range ⇑u := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    have h1 : w y = schemeChartToBase T gT (f y) := by
      show schemeChartToBase W gT y = _
      rw [hbase, Scheme.Hom.comp_apply]
    rw [h1]
    exact y.2
  let s : W.U ⟶ V := IsOpenImmersion.lift u w hwsub
  have hsw : s ≫ u = w := IsOpenImmersion.lift_fac u w hwsub
  -- the pullback conormal sheaf is free on the chart
  let M₀ := (Scheme.Modules.pullback w).obj N
  let F0 : W.U.Modules := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free W.U (ULift.{u} (Fin d))).obj
  let eW : M₀ ≅ F0 := by
    show (Scheme.Modules.pullback w).obj N ≅ F0
    rw [← hsw]
    exact ((Scheme.Modules.pullbackComp s u).app N).symm.trans
      (((Scheme.Modules.pullback s).mapIso eV).trans
        (Stacks.AlgebraicGeometry.ProjTwistMono.pullbackObjFreeIso s
          (ULift.{u} (Fin d))))
  let A : Type u := Γ(W.U, ⊤)
  -- the chart ring is nontrivial (it evaluates into a residue field), so it
  -- satisfies the strong rank condition
  have hA : Nontrivial A := by
    have y₀ : WV.toScheme := ⟨z₀, hz₀V⟩
    have hne : Nontrivial (W.U.residueField y₀) := inferInstance
    exact RingHom.domain_nontrivial (W.U.Γevaluation y₀).hom
  haveI := hA
  -- `Γ(M₀, ⊤)` is free of rank `d` over `A`
  haveI : IsIso (eW.hom.val.app (.op ⊤)) :=
    (Stacks.PresheafOfModules.isIso_iff_isIso_app eW.hom.val).mp
      ((SheafOfModules.forget _).mapIso eW).isIso_hom (.op ⊤)
  let Lin1 : Γ(M₀, ⊤) ≃ₗ[A] Γ(F0, ⊤) :=
    LinearEquiv.ofBijective (eW.hom.val.app (.op ⊤)).hom
      (ConcreteCategory.bijective_of_isIso (eW.hom.val.app (.op ⊤)))
  let LinA : Γ(M₀, ⊤) ≃ₗ[A] (ULift.{u} (Fin d) → A) :=
    Lin1.trans (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv
      (ULift.{u} (Fin d)) ⊤)
  -- over the slice of `W` in `T`, the free sheaf on `σ.I` has a coordinate basis
  -- of its sections (the slice ring sheaf is a sheaf of `CommRingCat`s)
  let O' : (Over T)ᵒᵖ ⥤ CommRingCat.{u + 1} := (Over.forget T).op ⋙ Pr
  have hO' : Presheaf.IsSheaf (Jc.over T) (O' ⋙ forget₂ CommRingCat RingCat) :=
    (Rsh.over T).property
  let B : Over T := Over.mk a
  let BBo : (Over T)ᵒᵖ := op B
  -- the sections module of `free σ.I` over the slice ring is free on `σ.I`
  let C' : Type _ := ↑((Rsh.over T).obj.obj BBo)
  let Fsec : Type _ :=
    ↑((_root_.SheafOfModules.free (R := Rsh.over T) σ.I).val.obj BBo)
  letI hC'mod : Module C' Fsec :=
    ModuleCat.isModule ((_root_.SheafOfModules.free (R := Rsh.over T) σ.I).val.obj BBo)
  have b' : Module.Basis σ.I C' Fsec := Stacks.SheafOfModules.freeCoordBasis hO' BBo
  let φ : A →+* C' := (βEquiv W).symm.toRingHom
  letI hAmod : Module A Fsec := Module.compHom Fsec φ
  have he : ∀ (s : C') (m : Fsec), (βEquiv W) s • m = s • m := by
    intro s m
    show φ ((βEquiv W) s) • m = s • m
    rw [show φ ((βEquiv W) s) = s from RingEquiv.symm_apply_apply (βEquiv W) s]
  let bA : Module.Basis σ.I A Fsec :=
    @Stacks.Module.Basis.ofRingEquiv A C' Fsec σ.I _ _ _ hAmod hC'mod
      (βEquiv W) he b'
  -- `σ.π` is an isomorphism; evaluate it on the slice sections
  let eπ := asIso σ.π
  have isoApp : IsIso (eπ.hom.val.app BBo) :=
    (Stacks.PresheafOfModules.isIso_iff_isIso_app eπ.hom.val).mp
      ((SheafOfModules.forget _).mapIso eπ).isIso_hom BBo
  let Lπ := LinearEquiv.ofBijective (eπ.hom.val.app BBo).hom
    (ConcreteCategory.bijective_of_isIso (eπ.hom.val.app BBo))
  -- the slice sections of `E` carry the `A`-module from the `ULift` of the
  -- global sections of `M₀`
  -- on these sections the `A`-action agrees with the restrict-scalars action
  have hsm : ∀ (r : A) (e : ↑((E.over T).val.obj BBo)),
      φ r • e = (show ↑((E.over T).val.obj BBo) from
        r • (show ULift.{u + 1} Γ(M₀, ⊤) from e)) := by
    intro r e
    apply ULift.ext
    have hdownL : ((φ r • e : ↑((E.over T).val.obj BBo)).down : Γ(M₀, ⊤)) =
        (((show P₀.obj (op W) from φ r) •
          (show (etaleModuleRealization X Z g N hNqc).val.obj (op W) from e)).down : Γ(M₀, ⊤)) := by
      rfl
    have hbeta : representedGlobalSectionsEvaluation W.U
          (globalFunctionsMap W.chart.inv.hom (show P₀.obj (op W) from φ r)) = r := by
      have h1 : βEquiv W (show P₀.obj (op W) from φ r) =
          representedGlobalSectionsEvaluation W.U
            (globalFunctionsMap W.chart.inv.hom (show P₀.obj (op W) from φ r)) := by
        dsimp [βEquiv]
        exact chartRealizationStructureRingPresheaf_equiv_globalSections_apply X W _
      have h2 : (show P₀.obj (op W) from φ r) = (βEquiv W).symm r := rfl
      rw [← h1, h2]
      exact RingEquiv.apply_symm_apply (βEquiv W) r
    have hcalc : (((show P₀.obj (op W) from φ r) •
          (show (etaleModuleRealization X Z g N hNqc).val.obj (op W) from e)).down : Γ(M₀, ⊤))
        = r • (show ULift.{u + 1} Γ(M₀, ⊤) from e).down := by
      rw [HodgeAtoms.etaleModuleRealization_smul_down X Z g N hNqc W
        (show P₀.obj (op W) from φ r)
        (show (etaleModuleRealization X Z g N hNqc).val.obj (op W) from e)]
      rw [hbeta]
      rfl
    exact hdownL.trans hcalc
  -- convert to an `A`-linear equivalence
  let eF : Fsec ≃ ULift.{u + 1} Γ(M₀, ⊤) :=
    { toFun := fun x => (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x)
      invFun := fun y => Lπ.symm (show ↑((E.over T).val.obj BBo) from y)
      left_inv := fun x => by
        change Lπ.symm (show ↑((E.over T).val.obj BBo) from
          (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x)) = x
        rw [show (show ↑((E.over T).val.obj BBo) from
          (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x)) = Lπ x from rfl]
        exact Lπ.symm_apply_apply x
      right_inv := fun y => by
        change (show ULift.{u + 1} Γ(M₀, ⊤) from
          Lπ (Lπ.symm (show ↑((E.over T).val.obj BBo) from y))) = y
        exact congrArg (fun z : ↑((E.over T).val.obj BBo) =>
          show ULift.{u + 1} Γ(M₀, ⊤) from z)
          (Lπ.apply_symm_apply (show ↑((E.over T).val.obj BBo) from y)) }
  let lAF : Fsec →ₗ[A] ULift.{u + 1} Γ(M₀, ⊤) :=
    { toFun := eF.toFun
      map_add' := fun x y => by
        change (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ (x + y)) =
          (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x) +
            (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ y)
        exact congrArg (fun z : ↑((E.over T).val.obj BBo) =>
          show ULift.{u + 1} Γ(M₀, ⊤) from z) (Lπ.map_add x y)
      map_smul' := fun r x => by
        change (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ (r • x)) =
          r • (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x)
        have hx : r • x = φ r • x := rfl
        have h1 : (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ (r • x)) =
            (show ULift.{u + 1} Γ(M₀, ⊤) from (φ r • Lπ x)) := by
          rw [hx]
          exact congrArg (fun z : ↑((E.over T).val.obj BBo) =>
            show ULift.{u + 1} Γ(M₀, ⊤) from z) (Lπ.map_smul (φ r) x)
        have h2 : (show ULift.{u + 1} Γ(M₀, ⊤) from (φ r • Lπ x)) =
            r • (show ULift.{u + 1} Γ(M₀, ⊤) from Lπ x) :=
          congrArg (fun z : ↑((E.over T).val.obj BBo) =>
            show ULift.{u + 1} Γ(M₀, ⊤) from z) (hsm r (Lπ x))
        exact h1.trans h2 }
  let lF : Fsec ≃ₗ[A] ULift.{u + 1} Γ(M₀, ⊤) :=
    LinearEquiv.ofBijective lAF eF.bijective
  exact nonempty_equiv_fin_of_basis_linearEquiv (A := A) (I := σ.I) (d := d)
    (F := Fsec) (M := ULift.{u + 1} Γ(M₀, ⊤)) bA lF
    ((ULift.moduleEquiv (R := A) (M := Γ(M₀, ⊤))).trans LinA)


end HodgeAtoms.Stack
