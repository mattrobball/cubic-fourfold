module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.lift_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.pseudo_torsor_cech_class_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.fixedSourceObstructionClass_eq_affineEtaleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_lifts_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {B T T' Tn Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i) (b' : T' ⟶ B)
    (i' : T ⟶ Tn) (hi' : IsSquareZeroThickening i') (bn : Tn ⟶ B)
    (α : Tn ⟶ T') (ha : i' ≫ α = i) (hb : α ≫ b' = bn)
    (q : Y ⟶ B) [Smooth q]
    {X X' Xn : AlgSpace.{u}} (j : X ⟶ X') (jn : X ⟶ Xn) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T') (πn : Xn ⟶ AlgSpace.ofScheme.obj Tn)
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (sqn : IsPullback jn π πn (AlgSpace.ofScheme.map i'))
    (fl : HoldsViaSome @Flat π'.hom) (fln : HoldsViaSome @Flat πn.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (hfn : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i' ≫ bn))
    (c : Xn ⟶ X') (hjc : jn ≫ c = j) (hcπ : c ≫ π' = πn ≫ AlgSpace.ofScheme.map α)

include ha hb hjc hcπ in
/-- Let a square-zero thickening of a base map to another one, compatibly with flat thickenings of an
algebraic space over them. The map of ideals induces a map of coefficient sheaves, given on scheme
charts by composition, which sends the obstruction class of the first thickening to that of the second. -/
theorem fixedSourceObstructionClass_map_of_ideal_map
    (κ : (Scheme.Modules.pullback α).obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hκ : κ ≫ i'.ker.sheafι = i.ker.pullbackSheafHom α ≫ (i.ker.comap α).sheafι) :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let Jn := (Scheme.Modules.pullback i').obj i'.ker.sheaf
    let hJ := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    let hJn := Scheme.Modules.isQuasicoherent_pullback i' i'.ker.sheaf
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    let Kn : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π Jn hJn
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i ≫ b') J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
    let Fn := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i' ≫ bn) Jn hJn X (π ≫ AlgSpace.ofScheme.map (i' ≫ bn)) π rfl f hfn)
    let v : J ⟶ Jn := (Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i' α).inv.app i.ker.sheaf ≫ (Scheme.Modules.pullback i').map κ
    ∃ φ : F ⟶ Fn,
      (∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
        let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
        let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Kn U (φ.hom.app (op U) D)).val.app
          (op (Over.mk (𝟙 U)))
        evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down)) ∧
      fixedSourceObstructionClass i' hi' bn q jn π πn sqn fln f hfn =
        Sheaf.H.map φ 1 (fixedSourceObstructionClass i hi b' q j π π' sq fl f hf) := by
  intro J Jn hJ hJn Ω OS ΩX K Kn F Fn v
  let _ : HasFiniteProducts (WithTerminal (Charts X)) :=
    schemeObjectSite_withTerminal_hasFiniteProducts X
  let _ : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  obtain ⟨φ, hφ, hφ'⟩ := exists_coefficientSheaf_map_chartEquiv q b' bn i i' J hJ Jn hJn π f hf hfn v
  obtain ⟨ψ, hψ⟩ := exists_canonicalDerivationPseudoTorsor_map i hi b' i' hi' bn α ha hb q j jn π π'
    πn sq sqn fl fln f hf hfn c hjc hcπ κ hκ φ hφ
  obtain ⟨V, hV, ⟨lifts⟩⟩ := existsSquareZeroAffineEtaleLocalLifts i hi b' q j π π' sq f hf
  obtain ⟨e, -⟩ := canonicalDerivationPseudoTorsor_exists_iso_localLift i hi b' q j π π' sq fl f hf
  let s : ∀ k, (canonicalDerivationPseudoTorsor i hi b' q j π π' sq fl f hf).sheaf.obj.obj
      (op (V.obj k)) := fun k => e.inv.hom.app (op (V.obj k)) (lifts k)
  refine ⟨φ, hφ', ?_⟩
  rw [fixedSourceObstructionClass_eq_affineEtaleClass i hi b' q j π π' sq fl f hf V hV s,
    fixedSourceObstructionClass_eq_affineEtaleClass i' hi' bn q jn π πn sqn fln f hfn V hV
      (fun k => ψ.hom.app (op (V.obj k)) (s k))]
  exact HodgeAtoms.PseudoTorsor.derivedCechClass_map.{0, u + 1, u + 1}
    (canonicalDerivationPseudoTorsor i hi b' q j π π' sq fl f hf)
    (canonicalDerivationPseudoTorsor i' hi' bn q jn π πn sqn fln f hfn) φ ψ hψ V.obj hV.1 s

end HodgeAtoms.Stack
