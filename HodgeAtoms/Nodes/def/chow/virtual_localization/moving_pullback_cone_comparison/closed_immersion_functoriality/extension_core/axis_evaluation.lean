module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_pairing
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Classical
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false


theorem coneSpecialization_axisRestriction {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X)
    {x u : X.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ u)
    (b : L.carrier.val.obj (op u)) :
    ((L.pullbackIso u).hom.app (op (Over.mk n))).hom (L.carrier.val.map n.op b) =
      n.base.pullbackSections (L.pullback u).obj ⊤
        (((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
          ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) b)) := by
  let M := (L.pullback u).obj
  let y := ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u)))).hom b
  let s := ((Scheme.Modules.pullbackId u.base).hom.app M).app ⊤ y
  have he : Scheme.Hom.pullbackSectionsLE (𝟙 u.base) M ⊤ ⊤ le_top s = y := by
    rw [Scheme.Hom.pullbackSectionsLE_top]
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackId u.base).hom.app M).app ⊤)).injective
    exact Scheme.Hom.pullbackSections_id _ _ _
  let f : Over.mk n ⟶ Over.mk (𝟙 u) := Over.homMk n (Category.comp_id n)
  have h := congrArg (fun k => k.hom b) ((L.pullbackIso u).hom.naturality f.op)
  refine h.trans ?_
  change M.bigPresheaf.map
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map f).op y =
    n.base.pullbackSections M ⊤ s
  refine (congrArg (fun z => M.bigPresheaf.map
    ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map f).op z) he.symm).trans ?_
  rw [Scheme.Modules.bigPresheaf_map_apply, ← Scheme.Hom.pullbackSectionsLE_top]
  exact Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M _ ⊤ le_top le_top s

theorem coneSpecialization_axisEvaluation {X : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule X)
    {x u : X.toSchPseudofunctor.CoGrothendieck} (n : x ⟶ u)
    {T : Scheme.{0}} (j : u.base ⟶ T) [AlgebraicGeometry.IsClosedImmersion j]
    (q : (L.pullback u).dual.obj ⟶ j.conormal.obj)
    (p : Over.mk n.base ⟶ Over.mk j.normalConeToBase)
    (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (L.pullback u)))
    (hφ : φ.left = p.left ≫ (normalConeToTotalSpace j (L.pullback u) q).left)
    {I : Type} [Fintype I] (b : I → L.carrier.val.obj (op u)) (r : I → Γ(x.base, ⊤))
    (hs : bundleChartSection L n φ =
      -(∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b i))))
    (i : I) (θ : Γ((L.pullback u).dual.obj, ⊤))
    (hd : ∀ l,
          let s := ((Scheme.Modules.pullbackId u.base).hom.app (L.pullback u).obj).app ⊤
            ((L.pullbackIso u).hom.app (op (Over.mk (𝟙 u))) (b l))
          (verticalEvaluation (L.pullback u) s).app ⊤ θ =
            if i = l then (1 : Γ(u.base, ⊤)) else 0) :
    r i = - normalConeSectionValue j (Over.mk n.base) p (q.app ⊤ θ) := by
  have e : φ = p ≫ normalConeToTotalSpace j (L.pullback u) q := Over.OverMorphism.ext hφ
  subst φ
  obtain ⟨l, hl, he⟩ := coneSpecialization_axisPairing (L.pullback u) j q (Over.mk n.base) p θ
  let D : L.carrier.val.obj (op x) →ₗ[Γ(x.base, ⊤)] Γ(x.base, ⊤) :=
    { toFun := fun z => l.app ⊤ (((L.pullbackIso u).hom.app (op (Over.mk n))).hom z)
      map_add' := fun z w => by rw [map_add, map_add]
      map_smul' := fun a z => by
        rw [map_smul, Scheme.Modules.Hom.app_smul]
        rfl }
  have hD : D (bundleChartSection L n (p ≫ normalConeToTotalSpace j (L.pullback u) q)) =
      normalConeSectionValue j (Over.mk n.base) p (q.app ⊤ θ) := by
    refine Eq.trans (congrArg (fun t => l.app ⊤ t) ?_) hl
    have hh := (bundleChartSection_eq_iff L n
      (p ≫ normalConeToTotalSpace j (L.pullback u) q) _).mp rfl
    exact (Equiv.symm_apply_eq _).mp ((Equiv.symm_apply_eq _).mp hh)
  have hval (a : I) : D (L.carrier.val.map n.op (b a)) = if i = a then 1 else 0 := by
    refine (congrArg (fun t => l.app ⊤ t) (coneSpecialization_axisRestriction L n (b a))).trans ?_
    refine (he _).trans ?_
    dsimp only [Over.mk_hom]
    rw [hd]
    split
    · exact map_one n.base.appTop.hom
    · exact map_zero n.base.appTop.hom
  rw [← hD, hs, map_neg, neg_neg, map_sum]
  simp only [map_smul, hval, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
end HodgeAtoms.Stack
