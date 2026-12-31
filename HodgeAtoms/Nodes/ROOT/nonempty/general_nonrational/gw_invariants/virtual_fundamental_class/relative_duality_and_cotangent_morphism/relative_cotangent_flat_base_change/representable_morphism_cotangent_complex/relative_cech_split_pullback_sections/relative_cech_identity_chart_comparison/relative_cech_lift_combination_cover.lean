module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackUnitGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

set_option quotPrecheck false in
local notation "D" => strictifyRepresentedDiagram
  (relativeCechDiagram f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
local notation "Tot" => SimplicialSpaceEtaleSite D
local notation "Et" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Lift" => relativeCechEtaleLift hS f hf a
local notation "P" => relativeCechEtalePullbackRepresentable hS f hf a

local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "RTot" => SimplicialSpaceEtaleSite.structureSheaf D
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "K" => SimplicialSpaceEtaleSite.topology D
local notation "ιL" => relativeCechLiftIdentification hS f hf a hX
local notation "post" => relativeCechEtaleLiftPostcompose hS f hf a hX
variable (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
set_option quotPrecheck false in
local notation "N" => (modulePullback O RTot ε).obj M

local notation "lin" => relativeCechLiftCombination hS f hf a hX M

/-- Every covering sieve in the total simplicial étale site is refined by a covering presieve
consisting of arrows in the same simplicial degree. -/
private theorem relativeCechVerticalCover (U₀ : Tot) (S₀ : Sieve U₀) (hS₀ : S₀ ∈ K U₀) :
    ∃ T : Presieve U₀, Sieve.generate T ∈ K U₀ ∧
      ∀ ⦃L : Tot⦄ (b : L ⟶ U₀), T b → S₀ b ∧ L.obj.right = U₀.obj.right := by
  let D₀ := strictifyRepresentedDiagram
    (relativeCechDiagram f a.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  let n := U₀.obj.right
  let V : AlgebraicSpaceEtaleObject (ofAlgSpace (D₀.obj n)).toSchPseudofunctor :=
    ⟨U₀.obj.left, ofPresheafHom U₀.obj.hom.hom,
      (isEtaleSpaceHom_iff _).1 U₀.property⟩
  let I := SimplicialSpaceEtaleSite.degreeInclusion D₀ n
  have hI : I.obj V = U₀ :=
    SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total U₀
  let e : I.obj V ≅ U₀ := eqToIso hI
  let Jₙ := etaleTopology (ofAlgSpace (D₀.obj n)).toSchPseudofunctor
  let S₁ : Sieve (I.obj V) := S₀.pullback e.hom
  have hS₁ : S₁ ∈ K (I.obj V) :=
    CategoryTheory.GrothendieckTopology.pullback_stable K e.hom hS₀
  let : I.IsContinuous Jₙ K :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D₀ n H)⟩
  let : I.IsCocontinuous Jₙ K := degreeInclusion_isCocontinuous D₀ n
  let R := S₁.functorPullback I
  have hR : R ∈ Jₙ V := I.cover_lift Jₙ K hS₁
  let Rmap := R.arrows.map I
  have hRmap : Sieve.generate Rmap ∈ K (I.obj V) := by
    change Sieve.generate (R.arrows.map I) ∈ K (I.obj V)
    rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_sieve]
    exact (CoverPreserving.of_isContinuous I Jₙ K).cover_preserve hR
  let T : Presieve U₀ := Rmap.pullback e.inv
  have hsub : (Sieve.generate Rmap).pullback e.inv ≤ Sieve.generate T := by
    intro Z z hz
    change Sieve.generate Rmap (z ≫ e.inv) at hz
    rcases hz with ⟨Y, u, v, hv, huv⟩
    obtain ⟨A, hA, g, hg, hmap⟩ := (Presieve.map_iff).mp hv
    have hvg : v = eqToHom hA.symm ≫ I.map g := by
      calc
        v = eqToHom hA.symm ≫ (eqToHom hA ≫ v) := by simp
        _ = eqToHom hA.symm ≫ I.map g := by rw [← hmap]
    have hTg : T (I.map g ≫ e.hom) := by
      change Rmap ((I.map g ≫ e.hom) ≫ e.inv)
      simpa using (Presieve.map_map hg)
    have hz' : z = (u ≫ eqToHom hA.symm) ≫ (I.map g ≫ e.hom) := by
      calc
        z = (z ≫ e.inv) ≫ e.hom := by simp
        _ = (u ≫ v) ≫ e.hom := by rw [huv]
        _ = (u ≫ (eqToHom hA.symm ≫ I.map g)) ≫ e.hom := by rw [hvg]
        _ = (u ≫ eqToHom hA.symm) ≫ (I.map g ≫ e.hom) := by simp [Category.assoc]
    exact ⟨I.obj A, u ≫ eqToHom hA.symm, I.map g ≫ e.hom, hTg, hz'.symm⟩
  refine ⟨T, CategoryTheory.GrothendieckTopology.superset_covering K hsub
    (CategoryTheory.GrothendieckTopology.pullback_stable K e.inv hRmap), ?_⟩
  intro L b hb
  change Rmap (b ≫ e.inv) at hb
  obtain ⟨A, hA, g, hg, hmap⟩ := (Presieve.map_iff).mp hb
  have hS₀g : S₀ (I.map g ≫ e.hom) := by
    simpa [R, S₁, Presieve.pullback] using hg
  have hS₀eq : S₀ (eqToHom hA ≫ b) := by
    have hcomp : I.map g ≫ e.hom = eqToHom hA ≫ b := by
      rw [hmap]
      simp [Category.assoc]
    rw [hcomp] at hS₀g
    exact hS₀g
  have hS₀b : S₀ b := by
    have h := S₀.downward_closed hS₀eq (eqToHom hA.symm)
    simpa [Category.assoc] using h
  have hAL : (I.obj A).obj.right = L.obj.right := congrArg (fun Z : Tot => Z.obj.right) hA
  have hIU : (I.obj V).obj.right = U₀.obj.right :=
    congrArg (fun Z : Tot => Z.obj.right) hI
  have hL : L.obj.right = n := hAL.symm.trans
    (SimplicialSpaceEtaleSite.degreeInclusion_obj_degree n A)
  have hU : n = U₀.obj.right :=
    (SimplicialSpaceEtaleSite.degreeInclusion_obj_degree n V).symm.trans hIU
  exact ⟨hS₀b, hL.trans hU⟩

/-- A lift to `W` and finitely many lifts to étale objects `Vs i` over the same total-site
object `G` factor simultaneously through a single étale object `V` over `W`. -/
private theorem relativeCechFiniteLiftProduct (W : Et) (G : Tot) (pG : Lift G W)
    (m : ℕ) (Vs : Fin m → Et) (qs : ∀ i : Fin m, Lift G (Vs i)) :
    ∃ (V : Et) (k : V ⟶ W) (π : ∀ i : Fin m, V ⟶ Vs i) (q : Lift G V),
      post k q = pG ∧ ∀ i : Fin m, post (π i) q = qs i := by
  have hpair_lift : ∀ (V₁ V₂ : Et) (q₁ : Lift G V₁) (q₂ : Lift G V₂),
      ∃ (V : Et) (p₁ : V ⟶ V₁) (p₂ : V ⟶ V₂) (q : Lift G V),
        post p₁ q = q₁ ∧ post p₂ q = q₂ := by
    intro V₁ V₂ q₁ q₂
    have hW := chartFibrePresheaf_isAlgebraicSpace X hX V₁ V₂
    have hv := compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale V₁ V₂ hW)) V₁.isEtale
    let V := chartFibreObject hW hv
    let p₁ : V ⟶ V₁ := chartFibreProj₁ hW hv
    let p₂ : V ⟶ V₂ := chartFibreProj₂ hW hv
    have hlim : Limits.IsLimit (Limits.BinaryFan.mk p₁ p₂) := chartFibreIsLimit hW hv
    let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
    have : Limits.PreservesLimitsOfShape (Discrete Limits.WalkingPair) uFunc :=
      (relativeCechEtalePullbackFunctor_preservesLimits hS f hf a hX).1
    let evalG := uFunc ⋙ sheafToPresheaf K (Type (u + 1)) ⋙
      (evaluation Totᵒᵖ (Type (u + 1))).obj (op G)
    have hlimG : Limits.IsLimit ((Limits.BinaryFan.mk p₁ p₂).map evalG) :=
      Limits.BinaryFan.isLimitMapConeEquiv (Limits.isLimitOfPreserves evalG hlim)
    let f₁ : PUnit.{u + 2} ⟶ evalG.obj V₁ := TypeCat.ofHom (fun _ => q₁)
    let f₂ : PUnit.{u + 2} ⟶ evalG.obj V₂ := TypeCat.ofHom (fun _ => q₂)
    let q : Lift G V := (Limits.BinaryFan.IsLimit.lift hlimG f₁ f₂) PUnit.unit
    have hq₁ : post p₁ q = q₁ :=
      congrArg (fun φ => φ PUnit.unit) (Limits.BinaryFan.IsLimit.lift_fst hlimG f₁ f₂)
    have hq₂ : post p₂ q = q₂ :=
      congrArg (fun φ => φ PUnit.unit) (Limits.BinaryFan.IsLimit.lift_snd hlimG f₁ f₂)
    exact ⟨V, p₁, p₂, q, hq₁, hq₂⟩
  induction m with
  | zero =>
    refine ⟨W, 𝟙 W, fun i => Fin.elim0 i, pG,
      (relativeCechEtaleLiftPostcompose_natural hS f hf a hX).2.1 W G pG,
      fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨V', k', π', q', hk', hπ'⟩ :=
      ih (fun i => Vs i.castSucc) (fun i => qs i.castSucc)
    obtain ⟨V, p₁, p₂, q, hp₁, hp₂⟩ := hpair_lift V' (Vs (Fin.last m)) q' (qs (Fin.last m))
    refine ⟨V, p₁ ≫ k', Fin.lastCases (motive := fun i => V ⟶ Vs i) p₂ (fun i => p₁ ≫ π' i), q,
      ?_, ?_⟩
    · rw [(relativeCechEtaleLiftPostcompose_natural hS f hf a hX).2.2 p₁ k' G q, hp₁, hk']
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hp₂
      · simpa [(relativeCechEtaleLiftPostcompose_natural hS f hf a hX).2.2 p₁ (π' j) G q,
          hp₁] using hπ' j

/-- Every local section of the pulled-back module restricts along a covering sieve to a finite
linear combination of basic pullback-unit sections evaluated on étale lifts. -/
private theorem relativeCechLiftBasicSpan_mem (U₀ : Tot) :
    let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
      sheafCompose J (forget AddCommGrpCat.{u + 1})
    let B := (SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
    let μ := (modulePullbackDirectImageAdjunction O RTot ε).unit.app M
    let η := F.map μ ≫ eqToHom (Functor.congr_obj
      (moduleDirectImage_comp_underlying (R := O) (S := RTot) ε) N)
    let tr := fun V : Et => (((ε).geometric.adj.homEquiv
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) B).trans
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv
        (yoneda.obj V) ((ε).geometric.R.obj B)).trans yonedaEquiv)).symm
    ∀ y₀ : (N).val.obj (op U₀),
    ∃ S₀ : Sieve U₀, S₀ ∈ K U₀ ∧
      ∀ ⦃G : Tot⦄ (j : G ⟶ U₀), S₀ j →
        ∃ (m : ℕ) (r : Fin m → (ringCatSheaf RTot).obj.obj (op G))
          (Vs : Fin m → Et) (xs : ∀ i : Fin m, M.val.obj (op (Vs i)))
          (qs : ∀ i : Fin m, Lift G (Vs i)),
          (show (N).val.obj (op G) from (N).val.map j.op y₀) =
            ∑ i : Fin m, r i •
              (show (N).val.obj (op G) from
                ((ιL (Vs i)).inv ≫ (tr (Vs i) (η.hom.app (op (Vs i)) (xs i))).hom).app
                  (op G) (qs i)) := by
  intro F B μ η tr y₀
  let UK := SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})
  let h_under := moduleDirectImage_comp_underlying (R := O) (S := RTot) ε
  let eqZ : ∀ Z : SheafOfModules.{u + 1} (ringCatSheaf RTot),
      F.obj ((moduleDirectImage ε).obj Z) ⟶ (ε).geometric.R.obj (UK.obj Z) :=
    fun Z => eqToHom (Functor.congr_obj h_under Z)
  let trOf : ∀ (V : Et) (Z_sheaf : Sheaf K (Type (u + 1))),
      ((ε).geometric.R.obj Z_sheaf).obj.obj (op V) ≃
        ((ε).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶ Z_sheaf) :=
    fun V Z_sheaf =>
      (((ε).geometric.adj.homEquiv
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) Z_sheaf).trans
        (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj V) ((ε).geometric.R.obj Z_sheaf)).trans yonedaEquiv)).symm
  let basicSection : ∀ (V : Et) (x : M.val.obj (op V)) (U₁ : Tot) (q : Lift U₁ V),
      (N).val.obj (op U₁) :=
    fun V x U₁ q => ((ιL V).inv ≫ (tr V (η.hom.app (op V) x)).hom).app (op U₁) q
  have htr_right : ∀ {Z₁ Z₂ : Sheaf K (Type (u + 1))} (ψ : Z₁ ⟶ Z₂) (V : Et)
      (s : ((ε).geometric.R.obj Z₁).obj.obj (op V)),
      trOf V Z₂ (((ε).geometric.R.map ψ).hom.app (op V) s) = trOf V Z₁ s ≫ ψ := by
    intro Z₁ Z₂ ψ V s
    apply (trOf V Z₂).symm.injective
    rw [Equiv.symm_apply_apply]
    change ((ε).geometric.R.map ψ).hom.app (op V) s =
      yonedaEquiv (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _)
        (((ε).geometric.adj.homEquiv _ _) (trOf V Z₁ s ≫ ψ)))
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
      yonedaEquiv_comp]
    change ((ε).geometric.R.map ψ).hom.app (op V) s =
      ((ε).geometric.R.map ψ).hom.app (op V) ((trOf V Z₁).symm (trOf V Z₁ s))
    rw [Equiv.symm_apply_apply]
  have heqZ_nat : ∀ {Z₁ Z₂ : SheafOfModules.{u + 1} (ringCatSheaf RTot)} (g : Z₁ ⟶ Z₂),
      F.map ((moduleDirectImage ε).map g) ≫ eqZ Z₂ = eqZ Z₁ ≫ (ε).geometric.R.map (UK.map g) := by
    intro Z₁ Z₂ g
    have h := Functor.congr_hom h_under g
    change (moduleDirectImage ε ⋙ F).map g ≫ eqZ Z₂ =
      eqZ Z₁ ≫ (UK ⋙ (ε).geometric.R).map g
    rw [h]
    simp only [eqZ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  have heval_nat : ∀ {Z₁ Z₂ : SheafOfModules.{u + 1} (ringCatSheaf RTot)} (g : Z₁ ⟶ Z₂)
      (V : Et) (s : ((moduleDirectImage ε).obj Z₁).val.obj (op V)) (U₁ : Tot) (q : Lift U₁ V),
      ((ιL V).inv ≫ (trOf V (UK.obj Z₂)
        ((eqZ Z₂).hom.app (op V) (((moduleDirectImage ε).map g).val.app (op V) s))).hom).app
          (op U₁) q =
      g.val.app (op U₁)
        (((ιL V).inv ≫ (trOf V (UK.obj Z₁)
          ((eqZ Z₁).hom.app (op V) s)).hom).app (op U₁) q) := by
    intro Z₁ Z₂ g V s U₁ q
    have h1 : (eqZ Z₂).hom.app (op V) (((moduleDirectImage ε).map g).val.app (op V) s) =
        ((ε).geometric.R.map (UK.map g)).hom.app (op V) ((eqZ Z₁).hom.app (op V) s) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (heqZ_nat g)) (op V)) s
    rw [h1, htr_right]
    rfl
  have heval_zero : ∀ {Z : SheafOfModules.{u + 1} (ringCatSheaf RTot)}
      (V : Et) (U₁ : Tot) (q : Lift U₁ V),
      ((ιL V).inv ≫ (trOf V (UK.obj Z)
        ((eqZ Z).hom.app (op V) (0 : ((moduleDirectImage ε).obj Z).val.obj (op V)))).hom).app
          (op U₁) q = (0 : Z.val.obj (op U₁)) := by
    intro Z V U₁ q
    have h0 : (((moduleDirectImage ε).map (0 : Z ⟶ Z)).val.app (op V)) 0 = 0 :=
      map_zero _
    have hstep := heval_nat (0 : Z ⟶ Z) V 0 U₁ q
    rw [h0] at hstep
    refine hstep.trans ?_
    change ((0 : Z.val ⟶ Z.val).app (op U₁)).hom _ = (0 : Z.val.obj (op U₁))
    rw [PresheafOfModules.zero_app]
    rfl
  have hdeterm : ∀ {Z : SheafOfModules.{u + 1} (ringCatSheaf RTot)}
      (V : Et) (s : ((moduleDirectImage ε).obj Z).val.obj (op V)),
      (∀ (U₁ : Tot) (q : Lift U₁ V),
        ((ιL V).inv ≫ (trOf V (UK.obj Z)
          ((eqZ Z).hom.app (op V) s)).hom).app (op U₁) q = (0 : Z.val.obj (op U₁))) → s = 0 := by
    intro Z V s hs
    have hnat : (ιL V).inv ≫ (trOf V (UK.obj Z) ((eqZ Z).hom.app (op V) s)).hom =
        (ιL V).inv ≫ (trOf V (UK.obj Z)
          ((eqZ Z).hom.app (op V) (0 : ((moduleDirectImage ε).obj Z).val.obj (op V)))).hom := by
      ext U₁ q
      exact (hs U₁.unop q).trans (heval_zero V U₁.unop q).symm
    have hhom : trOf V (UK.obj Z) ((eqZ Z).hom.app (op V) s) =
        trOf V (UK.obj Z)
          ((eqZ Z).hom.app (op V) (0 : ((moduleDirectImage ε).obj Z).val.obj (op V))) :=
      Sheaf.hom_ext ((cancel_epi (ιL V).inv).1 hnat)
    have heq : (eqZ Z).hom.app (op V) s =
        (eqZ Z).hom.app (op V) (0 : ((moduleDirectImage ε).obj Z).val.obj (op V)) :=
      (trOf V (UK.obj Z)).injective hhom
    have hinv_eq : (eqZ Z) ≫ eqToHom (Functor.congr_obj h_under Z).symm = 𝟙 _ := by
      simp [eqZ]
    have hcancel : ∀ a : ((moduleDirectImage ε).obj Z).val.obj (op V),
        (eqToHom (Functor.congr_obj h_under Z).symm).hom.app (op V)
          ((eqZ Z).hom.app (op V) a) = a := fun a =>
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hinv_eq) (op V)) a
    exact (hcancel s).symm.trans ((congrArg
      ((eqToHom (Functor.congr_obj h_under Z).symm).hom.app (op V)) heq).trans (hcancel 0))
  let T_basic : ∀ U₁ : Totᵒᵖ, Set ((N).val.obj U₁) :=
    fun U₁ => { z | ∃ (V : Et) (x : M.val.obj (op V)) (q : Lift U₁.unop V),
      z = basicSection V x U₁.unop q }
  have : (moduleDirectImage ε).Additive := Child1 ε
  have hEpi : Epi (Stacks.SheafOfModules.localSpan N T_basic).ι := by
    refine Stacks.Adjunction.epi_of_unit_comp_map_eq_zero
      (modulePullbackDirectImageAdjunction O RTot ε)
      (Stacks.SheafOfModules.localSpan N T_basic).ι ?_
    intro Z g hg
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Vop
    obtain ⟨V⟩ := Vop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((moduleDirectImage ε).map g).val.app (op V)) (μ.val.app (op V) x) = 0
    apply hdeterm V
    intro U₁ q
    refine (heval_nat g V (μ.val.app (op V) x) U₁ q).trans ?_
    have hFmap_val : ∀ {M₁ M₂ : SheafOfModules.{u + 1} (ringCatSheaf O)}
        (φ : M₁ ⟶ M₂) (y₁ : M₁.val.obj (op V)),
        (F.map φ).hom.app (op V) y₁ = φ.val.app (op V) y₁ := fun _ _ => rfl
    have hη_eq : η.hom.app (op V) x = (eqZ N).hom.app (op V) (μ.val.app (op V) x) :=
      congrArg ((eqZ N).hom.app (op V)) (hFmap_val μ x)
    have harg : ((ιL V).inv ≫ (trOf V (UK.obj N)
        ((eqZ N).hom.app (op V) (μ.val.app (op V) x))).hom).app (op U₁) q =
        basicSection V x U₁ q :=
      congrArg (fun a => ((ιL V).inv ≫ (tr V a).hom).app (op U₁) q) hη_eq.symm
    have hmem : basicSection V x U₁ q ∈
        (Stacks.SheafOfModules.localSpan N T_basic).obj (op U₁) :=
      Stacks.SheafOfModules.mem_localSpan (T := T_basic) ⟨V, x, q, rfl⟩
    exact (congrArg (g.val.app (op U₁)) harg).trans
      (Stacks.SheafOfModules.apply_eq_zero_of_mem_localSpan g hg hmem)
  refine ⟨Stacks.SheafOfModules.spanSieve N T_basic y₀,
    Stacks.SheafOfModules.spanSieve_mem_of_epi_ι (T := T_basic) y₀, ?_⟩
  intro G j hspan
  let yG : (N).val.obj (op G) := (N).val.map j.op y₀
  change yG ∈ Submodule.span ((ringCatSheaf RTot).obj.obj (op G))
    {y | ∃ (Z : Totᵒᵖ) (g : Z ⟶ op G) (z : (N).val.obj Z),
      z ∈ T_basic Z ∧ (N).val.map g z = y} at hspan
  obtain ⟨m, r, g, hsum⟩ := (Submodule.mem_span_set').1 hspan
  have hg_basic : ∀ i : Fin m,
      ∃ (Vi : Et) (xi : M.val.obj (op Vi)) (qi : Lift G Vi),
        (g i).1 = basicSection Vi xi G qi := by
    intro i
    rcases (g i).2 with ⟨Z, u, z, ⟨Vi, xi, qz, rfl⟩, hzu⟩
    refine ⟨Vi, xi, (P Vi).map u qz, ?_⟩
    rw [← hzu]
    have hnat : ∀ (N' : SheafOfModules.{u + 1} (ringCatSheaf RTot))
        (φ : P Vi ⟶ (UK.obj N').obj),
        N'.val.map u (φ.app Z qz) = φ.app (op G) ((P Vi).map u qz) := fun _ φ =>
      (NatTrans.naturality_apply φ u qz).symm
    exact hnat N ((ιL Vi).inv ≫ (tr Vi (η.hom.app (op Vi) xi)).hom)
  choose Vs xs qs hqs using hg_basic
  refine ⟨m, r, Vs, xs, qs, ?_⟩
  refine hsum.symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (fun (a : (ringCatSheaf RTot).obj.obj (op G)) (b : (N).val.obj (op G)) => a • b)
    rfl (hqs i)

/-- Locally on the source of an arrow, one can present a section and its
restriction by the same list of generators and coefficients. -/
@[blueprint "relative_cech_lift_combination_cover"]
theorem relativeCechLiftCombinationCover (W : Et) (U E : Tot) (p : Lift U W)
    (d : E ⟶ U) :
    let B := (SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
    ∀ y : B.obj.obj (op U),
    ∃ T : Presieve E, Sieve.generate T ∈ K E ∧
      ∀ ⦃L : Tot⦄ (b : L ⟶ E), T b → L.obj.right = E.obj.right ∧
        ∃ (G : Tot) (j : G ⟶ U) (c : L ⟶ G),
          G.obj.right = U.obj.right ∧ b ≫ d = c ≫ j ∧
          ∃ (V : Et) (k : V ⟶ W) (q : Lift G V) (m : ℕ)
            (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions G.obj.left.obj),
            post k q = (P W).map j.op p ∧
            post k ((P V).map c.op q) = (P W).map b.op ((P W).map d.op p) ∧
            q.liftedMap ≫ k.φ = ((P W).map j.op p).liftedMap ∧
            B.obj.map j.op y = lin x l (𝟙 G.obj.left) q ∧
            B.obj.map b.op (B.obj.map d.op y) = lin x l c.hom.left ((P V).map c.op q) := by
  intro B y
  let R₀ := SimplicialSpaceEtaleSite.structurePresheaf D ⋙
    commRingUniverseLift.{0, u + 1}
  have hR₀ : Presheaf.IsSheaf K R₀ :=
    simplicialSpaceEtaleSite_structurePresheaf_isSheaf D
  have hcoeff : ∀ (U₁ : Tot) (s : (RTot).obj.obj (op U₁)),
      ∃ l : globalFunctions U₁.obj.left.obj,
        (toSheafify K R₀).app (op U₁) (ULift.up l) = s := by
    intro U₁ s
    let e := CategoryTheory.isoSheafify K hR₀
    let r : R₀.obj (op U₁) := (e.inv.app (op U₁)) s
    refine ⟨r.down, ?_⟩
    have h' := CategoryTheory.Iso.inv_hom_id_app_apply e (op U₁) s
    change (e.hom.app (op U₁)) r = s
    simpa [r] using h'
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
    sheafCompose J (forget AddCommGrpCat.{u + 1})
  let UK := SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})
  let μ := (modulePullbackDirectImageAdjunction O RTot ε).unit.app M
  let η : F.obj M ⟶ (ε).geometric.R.obj B := F.map μ ≫ eqToHom (Functor.congr_obj
    (moduleDirectImage_comp_underlying (R := O) (S := RTot) ε) N)
  let tr : ∀ V : Et,
      ((ε).geometric.R.obj B).obj.obj (op V) ≃
        ((ε).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶ B) :=
    fun V =>
      (((ε).geometric.adj.homEquiv
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) B).trans
        (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj V) ((ε).geometric.R.obj B)).trans yonedaEquiv)).symm
  let basicSection : ∀ (V : Et) (x : M.val.obj (op V)) (U₁ : Tot) (q : Lift U₁ V),
      (N).val.obj (op U₁) :=
    fun V x U₁ q => ((ιL V).inv ≫ (tr V (η.hom.app (op V) x)).hom).app (op U₁) q
  have hlin_eq : ∀ {A : Spaces.AlgSpace.{u}} {V : Et} {U₁ : Tot} {m : ℕ}
      (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions A.obj)
      (t : U₁.obj.left ⟶ A) (q : Lift U₁ V),
      lin x l t q =
        ∑ i : Fin m,
          (show (ringCatSheaf RTot).obj.obj (op U₁) from
            (toSheafify K R₀).app (op U₁) (ULift.up (globalFunctionsMap t.hom (l i)))) •
          basicSection V (x i) U₁ q := by
    intro A V U₁ m x l t q
    refine (relativeCechLiftCombination_eq hS f hf a hX M x l t q).trans ?_
    dsimp only [basicSection, tr, η, μ, F, R₀]
  have hlin_eq_id : ∀ {V : Et} {U₁ : Tot} {m : ℕ}
      (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions U₁.obj.left.obj)
      (q : Lift U₁ V),
      lin x l (𝟙 U₁.obj.left) q =
        ∑ i : Fin m,
          (show (ringCatSheaf RTot).obj.obj (op U₁) from
            (toSheafify K R₀).app (op U₁) (ULift.up (l i))) •
          basicSection V (x i) U₁ q := by
    intro V U₁ m x l q
    refine (hlin_eq x l (𝟙 U₁.obj.left) q).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· • ·) ?_ rfl
    exact congrArg (fun s => ((toSheafify K R₀).app (op U₁) (ULift.up s)))
      (globalFunctionsMap_id_apply (l i))
  have hBmap : ∀ {U₁ U₂ : Tot} (c : U₁ ⟶ U₂)
      (N' : SheafOfModules.{u + 1} (ringCatSheaf RTot)) (z : N'.val.obj (op U₂)),
      (UK.obj N').obj.map c.op z = (show N'.val.obj (op U₁) from N'.val.map c.op z) :=
    fun _ _ _ => rfl
  have hlin : ∀ {G L : Tot} (c : L ⟶ G) {V : Et} (q : Lift G V)
      (m : ℕ) (x : Fin m → M.val.obj (op V))
      (l : Fin m → globalFunctions G.obj.left.obj),
      B.obj.map c.op (lin x l (𝟙 G.obj.left) q) =
        lin x l c.hom.left ((P V).map c.op q) := by
    intro G L c V q m x l
    refine (hBmap c N (lin x l (𝟙 G.obj.left) q)).trans ?_
    refine (congrArg ((N).val.map c.op) (hlin_eq_id x l q)).trans ?_
    refine Eq.trans ?_ (hlin_eq x l c.hom.left ((P V).map c.op q)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PresheafOfModules.map_smul]
    refine congrArg₂ (· • ·) ?_ ?_
    · have hnatR : ((ringCatSheaf RTot).obj.map c.op)
          ((toSheafify K R₀).app (op G) (ULift.up (l i))) =
          (toSheafify K R₀).app (op L) ((R₀.map c.op) (ULift.up (l i))) :=
        ConcreteCategory.congr_hom ((toSheafify K R₀).naturality c.op).symm (ULift.up (l i))
      have hmapR : (R₀.map c.op) (ULift.up (l i)) =
          ULift.up (globalFunctionsMap c.hom.left.hom (l i)) :=
        SimplicialSpaceEtaleSite.structurePresheaf_lift_map_apply D c (l i)
      exact hnatR.trans (congrArg ((toSheafify K R₀).app (op L)) hmapR)
    · have hnatB : ∀ (N' : SheafOfModules.{u + 1} (ringCatSheaf RTot))
          (φ : P V ⟶ (UK.obj N').obj),
          N'.val.map c.op (φ.app (op G) q) = φ.app (op L) ((P V).map c.op q) := fun _ φ =>
        (NatTrans.naturality_apply φ c.op q).symm
      exact hnatB N ((ιL V).inv ≫ (tr V (η.hom.app (op V) (x i))).hom)
  have htr_left : ∀ {V' V : Et} (k : V' ⟶ V) (s : ((ε).geometric.R.obj B).obj.obj (op V)),
      tr V' (((ε).geometric.R.obj B).obj.map k.op s) =
        (ε).geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k)) ≫ tr V s := by
    intro V' V k s
    apply (tr V').symm.injective
    rw [Equiv.symm_apply_apply]
    change ((ε).geometric.R.obj B).obj.map k.op s =
      yonedaEquiv (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _)
        (((ε).geometric.adj.homEquiv _ _)
          ((ε).geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k)) ≫
            tr V s)))
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_left,
      ← yonedaEquiv_naturality]
    change ((ε).geometric.R.obj B).obj.map k.op s =
      ((ε).geometric.R.obj B).obj.map k.op ((tr V).symm (tr V s))
    rw [Equiv.symm_apply_apply]
  have hbasic_post : ∀ {V' V : Et} (k : V' ⟶ V) (x : M.val.obj (op V))
      (G : Tot) (q' : Lift G V'),
      basicSection V' (M.val.map k.op x) G q' = basicSection V x G (post k q') := by
    intro V' V k x G q'
    have hη : η.hom.app (op V') (M.val.map k.op x) =
        ((ε).geometric.R.obj B).obj.map k.op (η.hom.app (op V) x) := by
      have hnat : ∀ (Z : Sheaf J (Type (u + 1))) (φ : F.obj M ⟶ Z),
          φ.hom.app (op V') (M.val.map k.op x) = Z.obj.map k.op (φ.hom.app (op V) x) :=
        fun _ φ => NatTrans.naturality_apply φ.hom k.op x
      exact hnat ((ε).geometric.R.obj B) η
    have hspec : (ιL V).hom.app (op G)
        (((ε).geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k))).hom.app
          (op G) ((ιL V').inv.app (op G) q')) = post k q' :=
      (relativeCechLiftIdentification_spec hS f hf a hX).1 k G q'
    have hinv : ((ε).geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k))).hom.app
        (op G) ((ιL V').inv.app (op G) q') = (ιL V).inv.app (op G) (post k q') := by
      have h1 := congrArg ((ιL V).inv.app (op G)) hspec
      have h2 := Iso.hom_inv_id_app_apply (ιL V) (op G)
        (((ε).geometric.L.map ((presheafToSheaf J (Type (u + 1))).map (yoneda.map k))).hom.app
          (op G) ((ιL V').inv.app (op G) q'))
      exact h2.symm.trans h1
    change (tr V' (η.hom.app (op V') (M.val.map k.op x))).hom.app (op G)
        ((ιL V').inv.app (op G) q') =
      (tr V (η.hom.app (op V) x)).hom.app (op G) ((ιL V).inv.app (op G) (post k q'))
    rw [hη, htr_left]
    exact congrArg ((tr V (η.hom.app (op V) x)).hom.app (op G)) hinv
  have hpost : ∀ {G L : Tot} (c : L ⟶ G) {V : Et} (q : Lift G V) (k : V ⟶ W),
      post k ((P V).map c.op q) = (P W).map c.op (post k q) := by
    intro G L c V q k
    exact (relativeCechEtaleLiftPostcompose_natural hS f hf a hX).1 k c q |>.symm
  obtain ⟨S₀, hS₀, hspan⟩ := relativeCechLiftBasicSpan_mem hS f hf a hX M U y
  obtain ⟨T₀, hT₀, hvert₀⟩ := relativeCechVerticalCover hS f hf a U S₀ hS₀
  let Q : Sieve E := (Sieve.generate T₀).pullback d
  have hQ : Q ∈ K E :=
    CategoryTheory.GrothendieckTopology.pullback_stable K d hT₀
  obtain ⟨T, hT, hvertical⟩ := relativeCechVerticalCover hS f hf a E Q hQ
  refine ⟨T, hT, ?_⟩
  intro L b hb
  obtain ⟨hbQ, hdegree⟩ := hvertical b hb
  change (Sieve.generate T₀).arrows (b ≫ d) at hbQ
  rcases hbQ with ⟨G, c, j, hj, hfactor⟩
  obtain ⟨hjS₀, hGdegree⟩ := hvert₀ j hj
  obtain ⟨m, r, Vs, xs, qs, hsum⟩ := hspan j hjS₀
  choose ls hls using fun i : Fin m => hcoeff G (r i)
  obtain ⟨V, k, π, q, hpost₀, hπ⟩ :=
    relativeCechFiniteLiftProduct hS f hf a hX W G ((P W).map j.op p) m Vs qs
  let x : Fin m → M.val.obj (op V) := fun i => M.val.map (π i).op (xs i)
  have hmap : q.liftedMap ≫ k.φ = ((P W).map j.op p).liftedMap :=
    congrArg relativeCechEtaleLift.liftedMap hpost₀
  have hy : B.obj.map j.op y = lin x ls (𝟙 G.obj.left) q := by
    refine (hBmap j N y).trans (Eq.trans ?_ (hlin_eq_id x ls q).symm)
    refine hsum.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂
      (fun (a : (ringCatSheaf RTot).obj.obj (op G)) (b : (N).val.obj (op G)) => a • b)
      (hls i).symm ?_
    have hstep2 : basicSection (Vs i) (xs i) G (qs i) =
        basicSection (Vs i) (xs i) G (post (π i) q) :=
      congrArg (basicSection (Vs i) (xs i) G) (hπ i).symm
    have hstep3 : basicSection (Vs i) (xs i) G (post (π i) q) =
        basicSection V (M.val.map (π i).op (xs i)) G q :=
      (hbasic_post (π i) (xs i) G q).symm
    have hstep4 : basicSection V (M.val.map (π i).op (xs i)) G q =
        basicSection V (x i) G q :=
      congrArg (fun a => basicSection V a G q) (rfl : (M.val.map (π i).op (xs i) : M.val.obj (op V)) = x i)
    refine Eq.trans ?_ (hstep2.trans (hstep3.trans hstep4))
    dsimp only [basicSection, tr, η, μ, F, B]
  have hpost₁ : post k ((P V).map c.op q) =
      (P W).map b.op ((P W).map d.op p) := by
    have hcomp₁ : (P W).map c.op ((P W).map j.op p) =
        (P W).map (c ≫ j).op p := by
      simpa only [← op_comp] using ((P W).map_comp_apply j.op c.op p).symm
    have hcomp₂ : (P W).map (c ≫ j).op p = (P W).map (b ≫ d).op p :=
      congrArg (fun (g : L ⟶ U) => (P W).map g.op p) hfactor
    have hcomp₃ : (P W).map (b ≫ d).op p =
        (P W).map b.op ((P W).map d.op p) := by
      simpa only [← op_comp] using (P W).map_comp_apply d.op b.op p
    exact (hpost c q k).trans
      ((congrArg ((P W).map c.op) hpost₀).trans (hcomp₁.trans (hcomp₂.trans hcomp₃)))
  have hy₂ : B.obj.map b.op (B.obj.map d.op y) =
      B.obj.map c.op (B.obj.map j.op y) := by
    have hfun₁ : B.obj.map b.op (B.obj.map d.op y) = B.obj.map (b ≫ d).op y := by
      simpa only [← op_comp] using (B.obj.map_comp_apply d.op b.op y).symm
    have hfun₂ : B.obj.map (b ≫ d).op y = B.obj.map (c ≫ j).op y :=
      congrArg (fun (g : L ⟶ U) => B.obj.map g.op y) hfactor.symm
    have hfun₃ : B.obj.map (c ≫ j).op y = B.obj.map c.op (B.obj.map j.op y) := by
      simpa only [← op_comp] using B.obj.map_comp_apply j.op c.op y
    exact hfun₁.trans (hfun₂.trans hfun₃)
  have hlin₂ : B.obj.map c.op (lin x ls (𝟙 G.obj.left) q) =
      lin x ls c.hom.left ((P V).map c.op q) := hlin c q m x ls
  refine ⟨hdegree, G, j, c, hGdegree, hfactor.symm, V, k,
    q, m, x, ls, hpost₀, hpost₁, hmap, hy, ?_⟩
  exact hy₂.trans ((congrArg (B.obj.map c.op) hy).trans hlin₂)

end HodgeAtoms.Stack
