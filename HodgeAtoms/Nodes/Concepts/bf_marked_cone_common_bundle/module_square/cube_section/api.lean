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
public section
open Opposite
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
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
/-- The chart projection condition on a compatible cube transports the actual signed sections. -/
theorem markedCubeSectionTransport
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u+1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))]
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(J'.over U').HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (J'.over U') AddCommGrpCat.{u+1}] [(J'.over U').WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u+1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))]
    [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [(K'.over V').HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify (K'.over V') AddCommGrpCat.{u+1}] [(K'.over V').WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).Additive] [PreservesFiniteLimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))]
    [PreservesFiniteColimits ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))]
    [∀ A : Over V, HasWeakSheafify ((K.over V).over A) (Type (u+1))]
    [∀ A : Over V, ((K.over V).over A).WEqualsLocallyBijective (Type (u+1))]
    [∀ A : Over V', HasWeakSheafify ((K'.over V').over A) (Type (u+1))]
    [∀ A : Over V', ((K'.over V').over A).WEqualsLocallyBijective (Type (u+1))]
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
    (ρ : P[r] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))
    (ρ' : P[r'] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))
    (σ : P[l] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))
    (σ' : P[l'] ≅ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))
    (X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R))) (Y : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R'))) (τ : (L[f]).obj X ≅ Y)
    (G : (SheafOfModules.{u+1} (ringCatSheaf T)) ⥤ (SheafOfModules.{u+1} (ringCatSheaf T'))) (B : (SheafOfModules.{u+1} (ringCatSheaf (T.over V))) ⥤ (SheafOfModules.{u+1} (ringCatSheaf (T'.over V'))))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B]
    (γ : P[φ] ≅ G) (β : P[g] ≅ B) (d : L[φ] ≅ D[G]) (b : L[g] ≅ D[B])
    (j₀ : (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V) ⋙ B ≅ G ⋙ (SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))
    (hj₀ : ∀ Z, ((modulePullbackCompIso l g).inv ≫ (modulePullbackTwoIso j).inv ≫
      (modulePullbackCompIso φ l').hom).app Z ≫ σ'.hom.app ((P[φ]).obj Z) ≫
      ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).map (γ.hom.app Z) =
      β.hom.app ((P[l]).obj Z) ≫ B.map (σ.hom.app Z) ≫ j₀.hom.app Z) :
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
      (_hb : ∀ Z, b.hom.app (Q.obj Z) = (η[g]).app Z ≫
        Q.map ((m[β.hom]).app Z) ≫ (Functor.mapDerivedCategoryFactors B).inv.app Z)

      [(P[w]).Additive] [(P[w']).Additive] [(P[h]).Additive]
      [(P[h]).IsEquivalence] [(P[g]).IsEquivalence]
      (M : (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))) (N : (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))) (t : (P[g]).obj M ≅ N)
      (A : (DerivedCategory ((SheafOfModules.{u+1} (ringCatSheaf (R)))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{u+1} (ringCatSheaf (T)))))
      (A' : (DerivedCategory ((SheafOfModules.{u+1} (ringCatSheaf (R')))))ᵒᵖ ⥤ DerivedCategory ((SheafOfModules.{u+1} (ringCatSheaf (T'))))),
    let C₀ := derivedSheafMonoidalClosedData T
    let C₁ := derivedSheafMonoidalClosedData T'
    let D₀ := (@MonoidalClosed.internalHom _ _ _ C₀).flip.obj (𝟙_ _)
    let D₁ := (@MonoidalClosed.internalHom _ _ _ C₁).flip.obj (𝟙_ _)
    let Z := A.obj (op X)
    let Z' := A'.obj (op Y)
    let O := (moduleDirectImage w).obj M
    let O' := (moduleDirectImage w').obj N
    let RR := (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (R)))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U)))
    let RR' := (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (R')))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U')))
    let z₀ := (homologyFunctor ((SheafOfModules.{u+1} (ringCatSheaf (T)))) 1).obj Z
    let z₁ := (homologyFunctor ((SheafOfModules.{u+1} (ringCatSheaf (T')))) 1).obj Z'
    let ψ := (L[v']).map τ.inv ≫ (S[f,φ,v,v',s]).inv.app X
    ∀ (ha : A = (L[v]).op ⋙ D₀) (ha' : A' = (L[v']).op ⋙ D₁)
      (ι : (D[G]).obj Z ⟶ Z'),
      ι ≫ (eqToIso ha').hom.app (op Y) = d.inv.app Z ≫ (L[φ]).map ((eqToIso ha).hom.app (op X)) ≫
        @monoidalInternalDualComparison _ _ _ _ _ _ C₀ C₁ (L[φ]) _ ((L[v]).obj X) ≫ D₁.map ψ.op →
    ∀ (z : SheafOfModules.dual M ⟶ ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)).obj z₀)
      (z' : SheafOfModules.dual N ⟶ ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).obj z₁)
      (x : RR.obj X ⟶ (singleFunctor _ (-1)).obj O)
      (y : RR'.obj Y ⟶ (singleFunctor _ (-1)).obj O'),
    MarkedSectionFactor U V R T v r l w c ρ σ X M A ha z x →
    MarkedSectionFactor U' V' R' T' v' r' l' w' c' ρ' σ' Y N A' ha' z' y →
    (∀ (E : L[r] ≅ RR) (E' : L[r'] ≅ RR'),
      (∀ Z, E.hom.app (Q.obj Z) = (η[r]).app Z ≫ Q.map ((m[ρ.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (R)))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R.over U)))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R) U))).inv.app Z) →
      (∀ Z, E'.hom.app (Q.obj Z) = (η[r']).app Z ≫ Q.map ((m[ρ'.hom]).app Z) ≫
        (Functor.mapDerivedCategoryFactors (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (R')))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (R'.over U')))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf R') U'))).inv.app Z) →
      let p := (L[h]).mapIso (E.symm.app X) ≪≫ (S[f,h,r,r',i]).app X ≪≫
        (L[r']).mapIso τ ≪≫ E'.app Y
      ∀ q : (P[h]).obj O ≅ O',
        (modulePullbackCompIso w g).inv.app O ≫ (modulePullbackTwoIso e).hom.app O ≫
          (modulePullbackCompIso h w').hom.app O ≫ (P[w']).map q.hom ≫
            (modulePullbackDirectImageAdjunction _ _ w').counit.app N =
          (P[g]).map ((modulePullbackDirectImageAdjunction _ _ w).counit.app M) ≫ t.hom →
        (L[h]).map x ≫ derivedSingleCochainComparison (P[h]) (L[h]) η[h] (-1) O ≫
          (singleFunctor _ (-1)).map q.hom = p.hom ≫ y) →
    letI : (P[g]).Monoidal := modulePullbackMonoidal _ _ g
    B.map z ≫ j₀.hom.app z₀ ≫ ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')).map
      ((H[G]).inv.app Z ≫ (homologyFunctor ((SheafOfModules.{u+1} (ringCatSheaf (T')))) 1).map ι) =
      (β.inv.app (SheafOfModules.dual M) ≫ monoidalInternalDualComparison (P[g]) M ≫
        (pre t.inv).app (𝟙_ _)) ≫ z' := by
  let := derived_monoidal_structure T
  let := (derivedSheafMonoidalClosed T).some
  let := derived_monoidal_structure T'
  let := (derivedSheafMonoidalClosed T').some
  let := derived_monoidal_structure (T.over V)
  let := (derivedSheafMonoidalClosed (T.over V)).some
  let := derived_monoidal_structure (T'.over V')
  let := (derivedSheafMonoidalClosed (T'.over V')).some
  let : (L[l]).Monoidal := (pullback_symmetric_monoidal _ _ l).toMonoidal
  let : (L[l']).Monoidal := (pullback_symmetric_monoidal _ _ l').toMonoidal
  let : (L[φ]).Monoidal := (pullback_symmetric_monoidal _ _ φ).toMonoidal
  let : (L[g]).Monoidal := (pullback_symmetric_monoidal _ _ g).toMonoidal

  let : (P[g]).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let : (P[g]).Monoidal := modulePullbackMonoidal _ _ g
  intro hd hb hw hw' hh eh eg M N t A A' C₀ C₁ D₀ D₁ Z Z' O O' RR RR' z₀ z₁ ψ
    ha ha' ι hι z z' x y hx hy hproj
  unfold MarkedSectionFactor at hx hy
  obtain ⟨u,a,hu,hx,hz⟩ := hx
  obtain ⟨u',a',hu',hy,hz'⟩ := hy
  have cube' := markedDualCubeAssembly v v' f φ s r r' l l' w w' h g c c' i j e cube
    ρ ρ' σ σ' X Y τ G B γ β d b j₀ hj₀ hd hb u u' hu hu'
  obtain ⟨E,E',_,_,hE,hE',_,_,I,hI,hdual⟩ := cube'
  let p := (L[h]).mapIso (E.symm.app X) ≪≫ (S[f,h,r,r',i]).app X ≪≫
    (L[r']).mapIso τ ≪≫ E'.app Y
  obtain ⟨q,hq,hs⟩ := markedMateClass w w' h g e M N t
  have hq' := hproj E E' hE hE' q (by simpa only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using hq)
  have hcycle := hs x y p.hom hq'
  let χ := (S[w,w',h,g,e]).symm.app (RR.obj X) ≪≫ (L[w']).mapIso p
  have hclass := markedProjectedTransport w w' g t χ _ _ hcycle B β b hb a a' hx hy
  have htr := markedRestrictedDualTransport C₀ (derivedSheafMonoidalClosed T).some C₁
    (derivedSheafMonoidalClosed T').some (L[φ]) D[G] d _ ψ ((eqToIso ha).app (op X))
    ((eqToIso ha').app (op Y)) ι hι (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T)))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))) D[B] (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T')))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))) I u u' _ hdual
  rw [hz,hz']
  exact markedHomologyTransport (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T)))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V))) D[B] D[G] (Functor.mapDerivedCategory (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T')))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)) B G ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V'))
    (homologyFunctor _ 1) (homologyFunctor _ 1) (homologyFunctor _ 1) (homologyFunctor _ 1)
    (Functor.mapDerivedCategoryCompHomologyFunctorIso (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T)))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T) V)) 1) H[B] H[G] (Functor.mapDerivedCategoryCompHomologyFunctorIso (C₁ := (SheafOfModules.{u+1} (ringCatSheaf (T')))) (C₂ := (SheafOfModules.{u+1} (ringCatSheaf (T'.over V')))) ((SheafOfModules.overFunctor.{u+1} (ringCatSheaf T') V')) 1) I j₀ _ _ _ ι _ a a' (hI Z) htr hclass

end HodgeAtoms.Stack
