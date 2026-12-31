module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.exact_ringed.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restriction_dual.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual_cube.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_derived_pullback_square_monoidal
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual_assembly.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_transport.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_factor.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_factor.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restricted_dual.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.homology_transport.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_factor.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.flat_factor.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.section_apply.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.cube_section.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.exact_pullback
public section
open Opposite
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "H[" F "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F 1
local notation "P[" f "]" => modulePullback _ _ f
local notation "L[" f "]" => ringedToposTotalLeftPullback _ _ f
local notation "η[" f "]" => ringedToposPullbackCochainComparison _ _ f
local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)
local notation "S[" f "," b "," c "," d "," e "]" =>
  ringedToposDerivedPullbackSquareIso f b c d e

set_option cleanup.letToHave false
set_option synthInstance.maxSize 512
theorem markedCubeSectionValue
    {C D : Type (1)} [SmallCategory C] [SmallCategory D]
    {C' D' : Type (1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{1}} {T : Sheaf K CommRingCat.{1}}
    {R' : Sheaf J' CommRingCat.{1}} {T' : Sheaf K' CommRingCat.{1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U))]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J' AddCommGrpCat.{1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(J'.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (J'.over U') AddCommGrpCat.{1}] [(J'.over U').WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf R') U')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf R') U'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf R') U'))]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V))]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K' AddCommGrpCat.{1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [(K'.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (K'.over V') AddCommGrpCat.{1}] [(K'.over V').WEqualsLocallyBijective AddCommGrpCat.{1}]
    [((SheafOfModules.overFunctor.{1} (ringCatSheaf T') V')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T') V'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{1} (ringCatSheaf T') V'))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R')))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T')))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R'.over U')))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T'.over V')))]
    [∀ A : Over V, HasWeakSheafify ((K.over V).over A) (Type (1))]
    [∀ A : Over V, ((K.over V).over A).WEqualsLocallyBijective (Type (1))]
    [∀ A : Over V', HasWeakSheafify ((K'.over V').over A) (Type (1))]
    [∀ A : Over V', ((K'.over V').over A).WEqualsLocallyBijective (Type (1))]
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    (e : RingedToposMorphism.Iso (w.comp g) (h.comp w'))
    (cube : ∀ X, (L[g]).map ((S[r,l,v,w,c]).inv.app X) ≫
      (S[φ,g,l,l',j]).hom.app ((L[v]).obj X) ≫ (L[l']).map ((S[f,φ,v,v',s]).hom.app X) =
      (S[w,w',h,g,e]).inv.app ((L[r]).obj X) ≫ (L[w']).map ((S[f,h,r,r',i]).hom.app X) ≫
      (S[r',l',v',w',c']).inv.app ((L[f]).obj X))
    (ρ : P[r] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U))
    (ρ' : P[r'] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf R') U'))
    (σ : P[l] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V))
    (σ' : P[l'] ≅ (SheafOfModules.overFunctor.{1} (ringCatSheaf T') V'))
    (X : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))) (Y : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R'))) (τ : (L[f]).obj X ≅ Y)
    (F : D' ⥤ D) [F.IsContinuous K' K] [F.IsCocontinuous K' K]
    [(Over.post (X := V') F).IsEquivalence]
    [(Over.post (X := V') F).IsDenseSubsite (K'.over V') (K.over (F.obj V'))]
    (k : F.obj V' ≅ V) (a : F.op ⋙ T.obj ≅ T'.obj) :
    let A₀ := Over.post (X := V') F ⋙ Over.map k.hom
    ∀ [A₀.IsContinuous (K'.over V') (K.over V)],
    let a₀ : A₀.op ⋙ (T.over V).obj ≅ (T'.over V').obj := Functor.isoWhiskerLeft (Over.forget V').op a
    let G := SheafOfModules.pushforward.{1} (F := F) (R := ringCatSheaf T) (S := ringCatSheaf T')
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
    let B := SheafOfModules.pushforward.{1} (F := A₀) (R := ringCatSheaf (T.over V))
      (S := ringCatSheaf (T'.over V')) ⟨Functor.whiskerRight a₀.inv (forget₂ CommRingCat RingCat.{1})⟩
    ∀ [G.IsEquivalence] [B.IsEquivalence]
      (γ : P[φ] ≅ G) (β : P[g] ≅ B) (d : L[φ] ≅ D[G])
      (j₀ : G ⋙ SheafOfModules.overFunctor (ringCatSheaf T') V' ≅ SheafOfModules.overFunctor (ringCatSheaf T) V ⋙ B)
      (hj : ∀ M (W : Over V') m, (j₀.hom.app M).val.app (op W) m = m)
    (hj₀ : ∀ Z, ((modulePullbackCompIso l g).inv ≫ (modulePullbackTwoIso j).inv ≫
      (modulePullbackCompIso φ l').hom).app Z ≫ σ'.hom.app ((P[φ]).obj Z) ≫
      ((SheafOfModules.overFunctor.{1} (ringCatSheaf T') V')).map (γ.hom.app Z) =
      β.hom.app ((P[l]).obj Z) ≫ B.map (σ.hom.app Z) ≫ j₀.inv.app Z),
    letI : (P[r]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ r).choose
    letI : (P[r']).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ r').choose
    letI : (P[l]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l).choose
    letI : (P[l']).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ l').choose
    letI : (P[φ]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
    letI : (P[g]).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    letI := derived_monoidal_structure T'
    letI := (derivedSheafMonoidalClosed T').some
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    letI := derived_monoidal_structure (T'.over V')
    letI := (derivedSheafMonoidalClosed (T'.over V')).some
    letI : (L[l]).Monoidal := (pullback_symmetric_monoidal _ _ l).toMonoidal
    letI : (L[l']).Monoidal := (pullback_symmetric_monoidal _ _ l').toMonoidal
    letI : (L[φ]).Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
    letI : (L[g]).Monoidal := (pullback_symmetric_monoidal _ _ g).toMonoidal
    ∀ (_hd : ∀ Z, d.hom.app (Q.obj Z) = (η[φ]).app Z ≫
        Q.map ((m[γ.hom]).app Z) ≫ (Functor.mapDerivedCategoryFactors G).inv.app Z)
      [(P[w]).Additive] [(P[w']).Additive] [(P[h]).Additive]
      [(P[h]).IsEquivalence]
      (M : (SheafOfModules.{1} (ringCatSheaf (T.over V)))) (N : (SheafOfModules.{1} (ringCatSheaf (T'.over V')))) (t : B.obj M ≅ N)
      (A : (DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (R)))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (T)))))
      (A' : (DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (R')))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{1} (ringCatSheaf (T'))))),
    let C₀ := derivedSheafMonoidalClosedData T
    let C₁ := derivedSheafMonoidalClosedData T'
    let D₀ := (@MonoidalClosed.internalHom _ _ _ C₀).flip.obj (𝟙_ _)
    let D₁ := (@MonoidalClosed.internalHom _ _ _ C₁).flip.obj (𝟙_ _)
    let Z := A.obj (op X)
    let Z' := A'.obj (op Y)
    let O := (moduleDirectImage w).obj M
    let O' := (moduleDirectImage w').obj N
    let RR := (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{1} (ringCatSheaf (R)))) (C₂ := (SheafOfModules.{1} (ringCatSheaf (R.over U)))) ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)))
    let RR' := (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{1} (ringCatSheaf (R')))) (C₂ := (SheafOfModules.{1} (ringCatSheaf (R'.over U')))) ((SheafOfModules.overFunctor.{1} (ringCatSheaf R') U')))
    let z₀ := (homologyFunctor ((SheafOfModules.{1} (ringCatSheaf (T)))) 1).obj Z
    let z₁ := (homologyFunctor ((SheafOfModules.{1} (ringCatSheaf (T')))) 1).obj Z'
    let ψ := (L[v']).map τ.inv ≫ (S[f,φ,v,v',s]).inv.app X
    ∀ (ha : A = (L[v]).op ⋙ D₀) (ha' : A' = (L[v']).op ⋙ D₁)
      (ι : (D[G]).obj Z ⟶ Z'),
      ι ≫ (eqToIso ha').hom.app (op Y) = d.inv.app Z ≫ (L[φ]).map ((eqToIso ha).hom.app (op X)) ≫
        @monoidalInternalDualComparison _ _ _ _ _ _ C₀ C₁ (L[φ]) _ ((L[v]).obj X) ≫ D₁.map ψ.op →
    ∀ (z : SheafOfModules.dual M ⟶ ((SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)).obj z₀)
      (z' : SheafOfModules.dual N ⟶ ((SheafOfModules.overFunctor.{1} (ringCatSheaf T') V')).obj z₁)
      {X₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))}
      {Y₀ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf R'))}
      (κ : X ⟶ X₀) (κ' : Y ⟶ Y₀)
      (x : RR.obj X₀ ⟶ (singleFunctor _ (-1)).obj O)
      (y : RR'.obj Y₀ ⟶ (singleFunctor _ (-1)).obj O'),
    MarkedSectionAfterDescent U V R T v r l w c ρ σ X κ M A ha z x →
    MarkedSectionAfterDescent U' V' R' T' v' r' l' w' c' ρ' σ' Y κ' N A' ha' z' y →
    (∀ (E : L[r] ≅ RR) (E' : L[r'] ≅ RR'),
      (∀ Z, E.hom.app (Q.obj Z) = (η[r]).app Z ≫ Q.map ((m[ρ.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors (C₁ := (SheafOfModules.{1} (ringCatSheaf (R)))) (C₂ := (SheafOfModules.{1} (ringCatSheaf (R.over U)))) ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) U))).inv.app Z) →
      (∀ Z, E'.hom.app (Q.obj Z) = (η[r']).app Z ≫ Q.map ((m[ρ'.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors (C₁ := (SheafOfModules.{1} (ringCatSheaf (R')))) (C₂ := (SheafOfModules.{1} (ringCatSheaf (R'.over U')))) ((SheafOfModules.overFunctor.{1} (ringCatSheaf R') U'))).inv.app Z) →
      let p := (L[h]).mapIso (E.symm.app X) ≪≫ (S[f,h,r,r',i]).app X ≪≫
        (L[r']).mapIso τ ≪≫ E'.app Y
      ∀ q : (P[h]).obj O ≅ O',
        (modulePullbackCompIso w g).inv.app O ≫ (modulePullbackTwoIso e).hom.app O ≫
          (modulePullbackCompIso h w').hom.app O ≫ (P[w']).map q.hom ≫
            (modulePullbackDirectImageAdjunction _ _ w').counit.app N =
          (P[g]).map ((modulePullbackDirectImageAdjunction _ _ w).counit.app M) ≫ (β.app M ≪≫ t).hom →
        (L[h]).map (RR.map κ ≫ x) ≫ derivedSingleCochainComparison (P[h]) (L[h]) η[h] (-1) O ≫
          (singleFunctor _ (-1)).map q.hom = p.hom ≫ RR'.map κ' ≫ y) →
    letI : (P[g]).Monoidal := modulePullbackMonoidal _ _ g
    let t₀ := (H[G]).inv.app Z ≫ (homologyFunctor (SheafOfModules.{1} (ringCatSheaf T')) 1).map ι
    let m := monoidalInternalDualComparison (P[g]) M ≫ (pre (β.app M ≪≫ t).inv).app (𝟙_ _)
    ∀ (W : Over V') (ξ : (SheafOfModules.dual M).val.obj (op (A₀.obj W))),
      t₀.val.app (op W.left) (z.val.app (op (A₀.obj W)) ξ) =
        z'.val.app (op W) ((β.inv.app (SheafOfModules.dual M) ≫ m).val.app (op W) ξ) := by
  refine @fun _ _ _ γ β d j₀ hj hj₀ hd _ _ _ _ M N t A A' ha ha' ι hι z z' X₀ Y₀ κ κ' x y hx hy hproj => ?_
  have := Functor.isEquivalence_of_iso β.symm
  refine Exists.elim (markedExactPullbackIso _ _ g _ β) fun b hb => ?_
  refine markedSectionTransportApply F k T T' a j₀ hj z z' _ _ ?_
  unfold MarkedSectionAfterDescent at hx hy
  exact markedCubeSectionTransport v v' f φ s r r' l l' w w' h g c c' i j e cube
    ρ ρ' σ σ' X Y τ _ _ γ β d b j₀.symm hj₀ hd hb M N (β.app M ≪≫ t) A A' ha ha' ι hι
    z z' _ _ hx hy hproj

end HodgeAtoms.Stack
