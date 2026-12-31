module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import Oka.AlgebraicGeometry.Modules.CocycleTwist

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
local notation "pb(" p ", " hX ", " hX' ")" =>
  Sheaf.modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))
    (inducedEtaleRingedToposMorphism p hX hX')

/-- Sections of a module on a scheme `Z` which are identified with the sections of an étale module
`N` over a family of charts `FF`, and sections on `Z'` identified with those of `p^* N` over charts
`GG`, together with a natural family of section pairs, give a map `E ⟶ m_* E'` which is the étale
pullback of sections, and which is a base change over every affine open of `Z`. -/
theorem exists_kappa_of_sectionPairs
    {X X' : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (N : ModEt[X]) (hN : N.IsQuasicoherent)
    {Z Z' : Scheme.{0}} (m : Z' ⟶ Z) [IsAffineHom m]
    (E : Z.Modules) (E' : Z'.Modules)
    (FF : Z.Opens ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (GG : Z'.Opens ⥤ AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (θ : ∀ O : Z.Opens, Γ(Z, O) ≃+* globalFunctions (FF.obj O).V.obj)
    (θ' : ∀ O : Z'.Opens, Γ(Z', O) ≃+* globalFunctions (GG.obj O).V.obj)
    (σ : ∀ O : Z.Opens, Γ(E, O) ≃+ N.val.obj (op (FF.obj O)))
    (σ' : ∀ O : Z'.Opens,
      Γ(E', O) ≃+ ((pb(p, hX, hX')).obj N).val.obj (op (GG.obj O)))
    (hσs : ∀ (O : Z.Opens) (r : Γ(Z, O)) (x : Γ(E, O)),
      σ O (r • x) = chartRingSection X (FF.obj O) (θ O r) • σ O x)
    (hσ's : ∀ (O : Z'.Opens) (r : Γ(Z', O)) (x : Γ(E', O)),
      σ' O (r • x) = chartRingSection X' (GG.obj O) (θ' O r) • σ' O x)
    (hσr : ∀ {O' O : Z.Opens} (i : O' ⟶ O) (x : Γ(E, O)),
      σ O' (E.val.map i.op x) = N.val.map (FF.map i).op (σ O x))
    (hσ'r : ∀ {O' O : Z'.Opens} (i : O' ⟶ O) (x : Γ(E', O)),
      σ' O' (E'.val.map i.op x) =
        ((pb(p, hX, hX')).obj N).val.map (GG.map i).op (σ' O x))
    (t : ∀ O : Z.Opens,
      (sectionPairPresheaf p (FF.obj O) hX hX').obj (op (GG.obj (m ⁻¹ᵁ O))))
    (ht : ∀ {O' O : Z.Opens} (i : O' ⟶ O),
      (sectionPairPresheaf p (FF.obj O) hX hX').map
          (GG.map ((TopologicalSpace.Opens.map m.base).map i)).op (t O) =
        ((sectionPairFunctor p hX hX').map (FF.map i)).hom.app (op (GG.obj (m ⁻¹ᵁ O')))
          (t O'))
    (htθ : ∀ (O : Z.Opens) (r : Γ(Z, O)),
      globalFunctionsMap (t O).1.hom (θ O r) = θ' (m ⁻¹ᵁ O) (m.app O r))
    (hFF : ∀ O : Z.Opens, IsAffineOpen O → IsAffineEtaleObject (FF.obj O))
    (hGG : ∀ O : Z.Opens, IsAffineOpen O → IsAffineEtaleObject (GG.obj (m ⁻¹ᵁ O))) :
    ∃ κ : E ⟶ (Scheme.Modules.pushforward m).obj E',
      (∀ (O : Z.Opens) (x : Γ(E, O)),
        σ' (m ⁻¹ᵁ O) (κ.app O x) =
          etaleSectionPullbackPub p hX hX' N (FF.obj O) (GG.obj (m ⁻¹ᵁ O)) (t O) (σ O x)) ∧
      ∀ O : Z.Opens, IsAffineOpen O → ∀ (T : Type) [AddCommGroup T]
        [Module Γ(Z', m ⁻¹ᵁ O) T] (g : Γ(E, O) → T), (∀ x y, g (x + y) = g x + g y) →
          (∀ (r : Γ(Z, O)) x, g (r • x) = m.app O r • g x) →
          ∃! g' : Γ(E', m ⁻¹ᵁ O) → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
            (∀ (r : Γ(Z', m ⁻¹ᵁ O)) z, g' (r • z) = r • g' z) ∧
            ∀ x, g' (κ.app O x) = g x := by
  let pub : ∀ O : Z.Opens, N.val.obj (op (FF.obj O)) →
      ((pb(p, hX, hX')).obj N).val.obj (op (GG.obj (m ⁻¹ᵁ O))) := fun O =>
    etaleSectionPullbackPub p hX hX' N (FF.obj O) (GG.obj (m ⁻¹ᵁ O)) (t O)
  have puba : ∀ O x y, pub O (x + y) = pub O x + pub O y := fun O x y =>
    etaleSectionPullbackPub_add p hX hX' N (FF.obj O) (GG.obj (m ⁻¹ᵁ O)) (t O) x y
  let k : ∀ O : Z.Opens, Γ(E, O) →+ Γ(E', m ⁻¹ᵁ O) := fun O =>
    AddMonoidHom.mk' (fun x => (σ' (m ⁻¹ᵁ O)).symm (pub O (σ O x))) (fun x y => by
      rw [map_add, puba, map_add])
  have hk : ∀ O x, σ' (m ⁻¹ᵁ O) (k O x) = pub O (σ O x) := fun O x =>
    (σ' (m ⁻¹ᵁ O)).apply_symm_apply _
  have ksmul : ∀ (O : Z.Opens) (r : Γ(Z, O)) (x : Γ(E, O)),
      k O (r • x) = (show Γ(E', m ⁻¹ᵁ O) from
        (m.app O r) • (show Γ(E', m ⁻¹ᵁ O) from k O x)) := by
    intro O r x
    apply (σ' (m ⁻¹ᵁ O)).injective
    refine (hk O _).trans ?_
    refine Eq.trans ?_ (hσ's (m ⁻¹ᵁ O) (m.app O r) (k O x)).symm
    rw [hσs, hk]
    refine (etaleSectionPullbackPub_smul p hX hX' N (FF.obj O) (GG.obj (m ⁻¹ᵁ O)) (t O)
      (θ O r) (σ O x)).trans ?_
    rw [htθ]
  have knat : ∀ {O' O : Z.Opens} (i : O' ⟶ O) (x : Γ(E, O)),
      k O' (E.val.map i.op x) =
        E'.val.map ((TopologicalSpace.Opens.map m.base).map i).op (k O x) := by
    intro O' O i x
    apply (σ' (m ⁻¹ᵁ O')).injective
    refine (hk O' _).trans ?_
    refine Eq.trans ?_ (hσ'r ((TopologicalSpace.Opens.map m.base).map i) (k O x)).symm
    rw [hσr, hk]
    have h1 := etaleSectionPullbackPub_map_restrict p hX hX' N (FF.obj O)
      (GG.map ((TopologicalSpace.Opens.map m.base).map i)) (t O) (σ O x)
    have h2 := etaleSectionPullbackPub_map_chart p hX hX' N (FF.map i)
      (GG.obj (m ⁻¹ᵁ O')) (t O') (σ O x)
    refine h2.trans (Eq.trans ?_ h1)
    rw [ht]
  let κ : E ⟶ (Scheme.Modules.pushforward m).obj E' :=
    Scheme.Modules.homMk (M := E) (N := (Scheme.Modules.pushforward m).obj E') k
      (fun O r x => ksmul O r x)
      (fun V W h x => knat (homOfLE h) x)
  have hκ : ∀ O x, κ.app O x = k O x := fun O x => Scheme.Modules.homMk_app _ _ _ O x
  refine ⟨κ, fun O x => ?_, fun O hO T _ _ g gadd gsmul => ?_⟩
  · rw [hκ]
    exact hk O x
  · let ι : globalFunctions (FF.obj O).V.obj →+* (Oet[X]).obj.obj (op (FF.obj O)) :=
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op (FF.obj O))).hom
    let ι' : globalFunctions (GG.obj (m ⁻¹ᵁ O)).V.obj →+*
        (Oet[X']).obj.obj (op (GG.obj (m ⁻¹ᵁ O))) :=
      ((toSheafify (etaleTopology X'.toSchPseudofunctor)
        (structurePresheaf X'.toSchPseudofunctor)).app (op (GG.obj (m ⁻¹ᵁ O)))).hom
    letI : Module Γ(Z, O) (N.val.obj (op (FF.obj O))) :=
      Module.compHom _ (ι.comp (θ O).toRingHom)
    letI : Module Γ(Z', m ⁻¹ᵁ O)
        (((pb(p, hX, hX')).obj N).val.obj (op (GG.obj (m ⁻¹ᵁ O)))) :=
      Module.compHom _ (ι'.comp (θ' (m ⁻¹ᵁ O)).toRingHom)
    have hsN : ∀ (r : Γ(Z, O)) (n : N.val.obj (op (FF.obj O))),
        r • n = chartRingSection X (FF.obj O) (θ O r) • n :=
      fun r n => by rw [chartRingSection_eq]; rfl
    have hsP : ∀ (r : Γ(Z', m ⁻¹ᵁ O))
        (w : ((pb(p, hX, hX')).obj N).val.obj (op (GG.obj (m ⁻¹ᵁ O)))),
        r • w = chartRingSection X' (GG.obj (m ⁻¹ᵁ O)) (θ' (m ⁻¹ᵁ O) r) • w :=
      fun r w => by rw [chartRingSection_eq]; rfl
    obtain ⟨-, -, huniv⟩ := chartPullback_extensionOfScalars p hX hX' N hN (FF.obj O) (hFF O hO)
      (GG.obj (m ⁻¹ᵁ O)) (hGG O hO) (t O) (θ O) (θ' (m ⁻¹ᵁ O)) (m.app O).hom (htθ O) hsN hsP
    obtain ⟨g', ⟨g'add, g'smul, g'g⟩, g'uniq⟩ := huniv (ULift.{1} T)
      (fun n => ⟨g ((σ O).symm n)⟩)
      (fun x y => by
        apply ULift.ext
        change g _ = g _ + g _
        rw [map_add, gadd])
      (fun r n => by
        apply ULift.ext
        change g ((σ O).symm (r • n)) = m.app O r • g ((σ O).symm n)
        rw [← gsmul]
        congr 1
        apply (σ O).injective
        rw [(σ O).apply_symm_apply, hσs, (σ O).apply_symm_apply]
        exact hsN r n)
    have hσ'κ : ∀ x, σ' (m ⁻¹ᵁ O) (κ.app O x) = pub O (σ O x) := fun x => by
      rw [hκ]; exact hk O x
    refine ⟨fun y => (g' (σ' (m ⁻¹ᵁ O) y)).down, ⟨fun x y => ?_, fun r z => ?_, fun x => ?_⟩, ?_⟩
    · change (g' (σ' (m ⁻¹ᵁ O) (x + y))).down = _
      rw [map_add, g'add]
      rfl
    · change (g' (σ' (m ⁻¹ᵁ O) (r • z))).down = _
      rw [hσ's, ← hsP]
      exact congrArg ULift.down (g'smul r (σ' (m ⁻¹ᵁ O) z))
    · change (g' (σ' (m ⁻¹ᵁ O) (κ.app O x))).down = _
      rw [hσ'κ]
      refine (congrArg ULift.down (g'g (σ O x))).trans ?_
      change g ((σ O).symm (σ O x)) = g x
      rw [(σ O).symm_apply_apply]
    · rintro g'' ⟨h1, h2, h3⟩
      have := g'uniq (fun w => ⟨g'' ((σ' (m ⁻¹ᵁ O)).symm w)⟩)
        ⟨fun x y => by
          apply ULift.ext
          change g'' _ = g'' _ + g'' _
          rw [map_add, h1],
         fun r z => by
          apply ULift.ext
          change g'' ((σ' (m ⁻¹ᵁ O)).symm (r • z)) = r • g'' ((σ' (m ⁻¹ᵁ O)).symm z)
          rw [← h2]
          congr 1
          apply (σ' (m ⁻¹ᵁ O)).injective
          rw [(σ' (m ⁻¹ᵁ O)).apply_symm_apply, hσ's, (σ' (m ⁻¹ᵁ O)).apply_symm_apply]
          exact hsP r z,
         fun n => by
          apply ULift.ext
          change g'' ((σ' (m ⁻¹ᵁ O)).symm (pub O n)) = g ((σ O).symm n)
          rw [← h3]
          congr 1
          apply (σ' (m ⁻¹ᵁ O)).injective
          rw [(σ' (m ⁻¹ᵁ O)).apply_symm_apply, hσ'κ, (σ O).apply_symm_apply]⟩
      funext y
      have e := congrArg (fun f => (f (σ' (m ⁻¹ᵁ O) y)).down) this
      change g'' ((σ' (m ⁻¹ᵁ O)).symm (σ' (m ⁻¹ᵁ O) y)) = _ at e
      rwa [(σ' (m ⁻¹ᵁ O)).symm_apply_apply] at e

end HodgeAtoms.Stack
